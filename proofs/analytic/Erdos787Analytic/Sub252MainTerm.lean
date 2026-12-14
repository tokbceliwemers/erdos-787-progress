import Erdos787Analytic.Sub250GapFibre
import Erdos787Analytic.Sub209Hp1Prod
import Erdos787Analytic.Sub230KMHp1
import Erdos787Analytic.Sub227ProducedScale
import Erdos787Analytic.Sub166AssemblyScale

/-!
# Sub252: MainTerm250 / FibrePair250 at produced tuples — conditional proof
from the uniform subset lemma, budgets, and the exact obstruction to that
lemma from doubling alone.

Scratch only: `C:\Temp\opencode\sub252_mainterm.lean` (+ `sub252_numeric.py`).
No edits to `proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub252_mainterm.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## Verdict (honest)

Definitions verbatim (Sub250): `MainTerm250 lam1 S := alpha250 S * |S|² ≤
lam1 * pairSet241c S S` with `alpha250 S = |S|/N`; `FibrePair250 lam2 S :=
∀ x∈S, |E_x| ≤ lam2/alpha250 S ∨ alpha250 S*|E_x|² ≤ lam2*pairSet241c S E_x`
(`E_x = extSet38 S 1 (const x)`); `GapFibre250loss` as in Sub250.

* (§1–§2, proved) Freiman-2 transfer `pairSet241c (X''.image f) (A.image f)
  = intPairCount X'' A` for `A ⊆ X''`, decoupling into the uniform integer
  hypothesis `UniformInt X'' lam := ∀ A⊆X'', |A|² ≤ lam * intPairCount X'' A`.
  From it, at any produced tuple, **`MainTerm250 lam S` and
  `FibrePair250 lam S`** (lam1 = lam2 = lam; with `lam = (Dd kf)^C` this is
  the target `Dd^{C1}` / `Dd^{C2}` form, `C1=C2=C`), in fact the stronger
  uniform statement `∀ V⊆S, |V|² ≤ lam*pairSet241c S V`.
* (§3, proved modulo the same uniform hypothesis) the Sub250 budgets
  `hbud0/hbud1/hbud2` for `lam1=lam2=(Dd kf)^C0`, `C0≤200`, `1≤C`, at
  produced tuples (density floor `α ≥ 1/(544·Dd^4)`, `log|S|≥kf^13/2048`,
  `log Dd ≤ 250·log kf+700`, `2^88≤kf`), hence `FirstMoment247`+`hBig237`+
  `Scale236` modulo `UniformInt`.
* (§4, proved) the all-tuples square identity and its Jensen consequence
  giving the main term in `GapFibre250loss` modulo `UniformInt`, and a
  conditional `GapFibre250loss lamGap` under two explicit numeric
  hypotheses (bad-square mass ≤ main/2; the resulting F_k domination).
  The bad-square bound is the exact remaining gap input: it does **not**
  follow from the gap condition `midRep(U)>|S|` alone (see header of
  `GapFibre250loss_of_uniform250`).
* (§5, proved) **exact obstruction to the covering route**: the uniform
  lemma `∀X A, |X+X|≤K|X| → |A|²≤K^C·intPairCount X A` is **false for
  every fixed C** (Behrend sphere: `X=A=` encoded sphere in base `2t`,
  `intPairCount X X = |X|` by 3-AP-freeness, while `|X| > K^C` for
  `K ≍ 2^m·poly(m,t)` with `m=2C+4`, `t` large).  Hence no proof of
  `UniformInt` from doubling/covering numbers alone exists; any proof of
  `MainTerm250 (Dd^C)` / `FibrePair250 (Dd^C)` at produced tuples must use
  further produced structure (ThresholdData condition 6 / hp1-scale
  information), not just `|Xp+Xp|≤Dd·|Xp|`.  The Behrend family there does
  not meet the produced scale `log|X|≥kf^13/2048` together with
  `K≤Dd kf`, so this does not disprove the produced statements; it kills
  the doubling-only route (§5 header).

Exact remaining for produced `MainTerm250/FibrePair250` with
`lam=(Dd kf)^C`: a proof of `UniformInt X'' lam` (or of the two conclusions
directly) using produced structure beyond doubling.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub250GapFibre
open Erdos787Analytic.Sub247Pairstep
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub231WeakFibre
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub252MainTerm

set_option maxRecDepth 8192

/-! ## §1. Integer pair count and Freiman transfer -/

/-- Integer pair count `#{a,b∈A : ∃z∈X, a+b=z+z}` (real cast). -/
noncomputable def intPairCount (X A : Finset ℤ) : ℝ :=
  ((((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ X.image (fun z => z + z))).card : ℝ))

/-- `f` is injective on `X''` from `IsAddFreimanIso 2` (via `{a,a}`/`{b,b}`). -/
theorem injOn_of_freiman252 {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    Set.InjOn f ↑X'' := by
  intro a ha b hb hab
  have hsA : ∀ ⦃x : ℤ⦄, x ∈ ({a, a} : Multiset ℤ) → x ∈ (↑X'' : Set ℤ) := by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact ha
  have htA : ∀ ⦃x : ℤ⦄, x ∈ ({b, b} : Multiset ℤ) → x ∈ (↑X'' : Set ℤ) := by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hb
    · exact hb
  have hcard1 : Multiset.card ({a, a} : Multiset ℤ) = 2 := by
    simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
  have hcard2 : Multiset.card ({b, b} : Multiset ℤ) = 2 := by
    simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
  have hiff := hf.map_sum_eq_map_sum (s := ({a, a} : Multiset ℤ))
    (t := ({b, b} : Multiset ℤ)) hsA htA hcard1 hcard2
  have hmap : (({a, a} : Multiset ℤ).map f).sum =
      (({b, b} : Multiset ℤ).map f).sum := by
    simp [hab]
  have hsum : a + a = b + b := by
    have h := hiff.mp hmap
    simpa using h
  linarith

/-- Forward Freiman transport: `a+b=z+z` in `ℤ` gives `f a+f b=f z+f z`. -/
theorem map_add_eq_of_add_eq252 {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {a b z : ℤ} (ha : a ∈ X'') (hb : b ∈ X'') (hz : z ∈ X'')
    (h : a + b = z + z) : f a + f b = f z + f z := by
  have hsA : ∀ ⦃x : ℤ⦄, x ∈ ({a, b} : Multiset ℤ) → x ∈ (↑X'' : Set ℤ) := by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have htA : ∀ ⦃x : ℤ⦄, x ∈ ({z, z} : Multiset ℤ) → x ∈ (↑X'' : Set ℤ) := by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hz
    · exact hz
  have hcard1 : Multiset.card ({a, b} : Multiset ℤ) = 2 := by
    simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
  have hcard2 : Multiset.card ({z, z} : Multiset ℤ) = 2 := by
    simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
  have hiff := hf.map_sum_eq_map_sum (s := ({a, b} : Multiset ℤ))
    (t := ({z, z} : Multiset ℤ)) hsA htA hcard1 hcard2
  have hsum : (({a, b} : Multiset ℤ)).sum = (({z, z} : Multiset ℤ)).sum := by
    simpa using h
  have hmap := hiff.mpr hsum
  simpa using hmap

/-- **Transfer**: for `A ⊆ X''`, `pairSet241c (X''.image f) (A.image f)
= intPairCount X'' A`. -/
theorem pairSet_image_eq_intPairCount252 {N : ℕ} [NeZero N] {X'' A : Finset ℤ}
    (hAX : A ⊆ X'') {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    pairSet241c (X''.image f) (A.image f) = intPairCount X'' A := by
  classical
  have hinj := injOn_of_freiman252 hf
  unfold pairSet241c intPairCount Sub38ExtensionEnergy.twoS38
  congr 1
  symm
  apply Finset.card_bij (fun (p : ℤ × ℤ) _ => (f p.1, f p.2))
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpmem, hpsum⟩ := hp
    rw [Finset.mem_product] at hpmem ⊢
    refine ⟨⟨Finset.mem_image.mpr ⟨p.1, hpmem.1, rfl⟩,
      Finset.mem_image.mpr ⟨p.2, hpmem.2, rfl⟩⟩, ?_⟩
    obtain ⟨z, hzX, hzsum⟩ := Finset.mem_image.mp hpsum
    refine Finset.mem_image.mpr ⟨f z, Finset.mem_image.mpr ⟨z, hzX, rfl⟩, ?_⟩
    exact (map_add_eq_of_add_eq252 hf (hAX hpmem.1) (hAX hpmem.2) hzX hzsum.symm).symm
  · intro p hp q hq hpq
    simp only [Prod.mk.injEq] at hpq
    have haX : p.1 ∈ (↑X'' : Set ℤ) := by
      rw [Finset.mem_coe]
      exact hAX (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hbX : p.2 ∈ (↑X'' : Set ℤ) := by
      rw [Finset.mem_coe]
      exact hAX (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hqaX : q.1 ∈ (↑X'' : Set ℤ) := by
      rw [Finset.mem_coe]
      exact hAX (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    have hqbX : q.2 ∈ (↑X'' : Set ℤ) := by
      rw [Finset.mem_coe]
      exact hAX (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
    exact Prod.ext (hinj haX hqaX hpq.1) (hinj hbX hqbX hpq.2)
  · intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqmem, hqsum⟩ := hq
    rw [Finset.mem_product] at hqmem
    obtain ⟨a, haA, hau⟩ := Finset.mem_image.mp hqmem.1
    obtain ⟨b, hbA, hbv⟩ := Finset.mem_image.mp hqmem.2
    obtain ⟨w, hwS, hwsum⟩ := Finset.mem_image.mp hqsum
    obtain ⟨z, hzX, hzw⟩ := Finset.mem_image.mp hwS
    refine ⟨(a, b), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨haA, hbA⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨z, hzX, ?_⟩
      have hfab : f a + f b = f z + f z := by
        calc f a + f b = q.1 + q.2 := by rw [hau, hbv]
          _ = w + w := hwsum.symm
          _ = f z + f z := by rw [hzw]
      exact (eq_add_of_freimanIso_map_add_eq hf (hAX haA) (hAX hbA) hzX hfab).symm
    · exact Prod.ext hau hbv

/-- **Transfer for arbitrary `V ⊆ S`**: with preimage
`A = X''.filter (f · ∈ V)`, `pairSet241c S V = intPairCount X'' A` and
`|V| = |A|`. -/
theorem pairSet_eq_intPairCount_preimage252 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {V : Finset (ZMod N)} (hVS : V ⊆ X''.image f) :
    pairSet241c (X''.image f) V
      = intPairCount X'' (X''.filter (fun a => f a ∈ V))
    ∧ (V.card : ℝ) = (((X''.filter (fun a => f a ∈ V)).card : ℝ)) := by
  classical
  set A := X''.filter (fun a => f a ∈ V) with hAdef
  have hAimage : A.image f = V := by
    ext v
    simp only [Finset.mem_image, hAdef, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨-, hav⟩, rfl⟩
      exact hav
    · intro hv
      obtain ⟨a, haX, rfl⟩ := Finset.mem_image.mp (hVS hv)
      exact ⟨a, ⟨haX, hv⟩, rfl⟩
  have hcard : (A.image f).card = A.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hf
      (Finset.filter_subset _ _)
  refine ⟨?_, ?_⟩
  · rw [← hAimage]
    exact pairSet_image_eq_intPairCount252 (Finset.filter_subset _ _) hf
  · rw [← hAimage, hcard]

/-! ## §2. Uniform hypothesis ⇒ MainTerm250 + FibrePair250 -/

/-- **Uniform integer subset lemma (`UniformInt X'' lam`)**: every
`A ⊆ X''` has `|A|² ≤ lam * intPairCount X'' A`. -/
def UniformInt252 (X'' : Finset ℤ) (lam : ℝ) : Prop :=
  ∀ A ⊆ X'', (A.card : ℝ) ^ 2 ≤ lam * intPairCount X'' A

/-- `alpha250 S ≤ 1` and `0 ≤ alpha250 S`. -/
theorem alpha250_le_one252 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    alpha250 S ≤ 1 ∧ 0 ≤ alpha250 S := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hcardle : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  unfold alpha250
  exact ⟨(div_le_one hNpos).mpr hcardle, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

/-- Uniform integer lemma ⇒ uniform modular lemma:
`∀ V⊆S, |V|² ≤ lam*pairSet241c S V`. -/
theorem uniformZMod252 {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {lam : ℝ} (hU : UniformInt252 X'' lam) :
    ∀ V ⊆ X''.image f, (V.card : ℝ) ^ 2 ≤ lam * pairSet241c (X''.image f) V := by
  intro V hVS
  obtain ⟨hpair, hcard⟩ := pairSet_eq_intPairCount_preimage252 hf hVS
  rw [hpair, hcard]
  exact hU _ (Finset.filter_subset _ _)

/-- **MainTerm250 from `UniformInt252`**: `MainTerm250 lam (X''.image f)`
(using only `alpha250 ≤ 1`). -/
theorem MainTerm250_of_uniform252 {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {lam : ℝ} (hU : UniformInt252 X'' lam) :
    MainTerm250 lam (X''.image f) := by
  have hα := (alpha250_le_one252 (X''.image f)).1
  have hαnn := (alpha250_le_one252 (X''.image f)).2
  have hunif := uniformZMod252 hf hU (X''.image f) (Finset.Subset.refl _)
  unfold MainTerm250
  refine le_trans ?_ hunif
  exact mul_le_of_le_one_left (sq_nonneg _) hα

/-- **FibrePair250 from `UniformInt252`**: `FibrePair250 lam (X''.image f)`
(right disjunct via `alpha250 ≤ 1`). -/
theorem FibrePair250_of_uniform252 {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {lam : ℝ} (hU : UniformInt252 X'' lam) :
    FibrePair250 lam (X''.image f) := by
  intro x hxS
  right
  have hα := (alpha250_le_one252 (X''.image f)).1
  have hunif := uniformZMod252 hf hU
    (Sub38ExtensionEnergy.extSet38 (X''.image f) 1 (fun _ => x))
    (Sub38ExtensionEnergy.extSet38_subset _ _ _)
  refine le_trans ?_ hunif
  exact mul_le_of_le_one_left (sq_nonneg _) hα

/-- **Produced form**: at a produced tuple, `UniformInt252 X'' lam` gives
`MainTerm250 lam (X''.image f) ∧ FibrePair250 lam (X''.image f)`.  With
`lam = (Dd kf)^C` this is `lam1 = lam2 = (Dd kf)^C` (target C1=C2=C). -/
theorem MainTerm_and_FibrePair_produced252 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {lam : ℝ} (hU : UniformInt252 X'' lam) :
    MainTerm250 lam (X''.image f) ∧ FibrePair250 lam (X''.image f) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _, _, _, _⟩ := hprod
  exact ⟨MainTerm250_of_uniform252 hf hU, FibrePair250_of_uniform252 hf hU⟩

/-! ## §3. Budgets `hbud0/hbud1/hbud2` at produced tuples for `lam=(Dd kf)^C0`

Density floor `alpha250 S ≥ 1/(544·(Dd kf)^4)` (Sub230 `density34_min230`),
`log (Dd kf) ≤ 250·log kf + 700` (Sub166 `log_Mdbl_le_166`),
`log|S| ≥ kf^13/2048` (Sub227), `2^88 ≤ kf` (Sub215), `1 ≤ C`. -/

/-- `Real.log x ≤ x` for `x>0`. -/
theorem log_le_self252 {x : ℝ} (hx : 0 < x) : Real.log x ≤ x :=
  le_trans (Real.log_le_sub_one_of_pos hx) (by linarith)

/-- `log (Dd kf) ≤ 250·log kf + 700` (`2≤kf`). -/
theorem log_Dd_le252 {kf : ℕ} (hk2 : 2 ≤ kf) :
    Real.log (Sub69MdblBound.Dd kf) ≤ 250 * Real.log (kf : ℝ) + 700 := by
  have hk1 : 1 ≤ kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith
  have hle : Sub69MdblBound.Dd kf ≤ Sub69MdblBound.Mdbl kf := by
    have heq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [heq]
    linarith [hDdpos.le]
  exact le_trans (Real.log_le_log hDdpos hle)
    (Sub166AssemblyScale.log_Mdbl_le_166 kf hk2)

/-- Numeric domination: `a*L+b ≤ (1000*L)^12` for `L≥60`, `a≤200000`,
`b≤2000000` (via `(1000L)^12 ≥ 1000^12·L`). -/
theorem poly_le_pow252 {L a b : ℝ} (hL : 60 ≤ L) (ha : a ≤ 200000)
    (hb : b ≤ 2000000) : a * L + b ≤ (1000 * L) ^ 12 := by
  have hLnn : (0 : ℝ) ≤ L := by linarith
  have hpow : (1000 : ℝ) ^ 12 * L ≤ (1000 * L) ^ 12 := by
    rw [mul_pow]
    have h1 : L ≤ L ^ 12 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hcoef : (2200000 : ℝ) ≤ (1000 : ℝ) ^ 12 := by norm_num
  have hstep : a * L + b ≤ 2200000 * L := by
    have h1 : a * L ≤ 200000 * L :=
      mul_le_mul_of_nonneg_right ha hLnn
    have h2 : b ≤ 2000000 * L := by
      calc b ≤ 2000000 := hb
        _ ≤ 2000000 * L := by
            have h60 : (1 : ℝ) ≤ L := by linarith
            calc (2000000 : ℝ) = 2000000 * 1 := by ring
              _ ≤ 2000000 * L :=
                  mul_le_mul_of_nonneg_left h60 (by norm_num)
    linarith [h1, h2]
  exact le_trans hstep (le_trans
    (mul_le_mul_of_nonneg_right hcoef hLnn) hpow)

/-- Density floor in `alpha250` form at a produced tuple:
`1/(544·(Dd kf)^4) ≤ alpha250 (X''.image f)`, and `0<|S|`. -/
theorem alpha_ge252 {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
    {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    1 / (544 * (Sub69MdblBound.Dd kf) ^ 4) ≤ alpha250 (X''.image f)
      ∧ 0 < (X''.image f).card := by
  obtain ⟨hdata, _, _, _, _, _, _, hXpne, _, _, hhalf, hf, _, _, hNbound, _⟩ := hprod
  have hk2 : 2 ≤ kf := (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hk1 : 1 ≤ kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith
  have hdens := Erdos787Analytic.Sub230KMHp1.density34_min230 hk2 hXpne hhalf hf hNbound
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hMdblEq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
  have hα : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4) ≤ alpha250 (X''.image f) := by
    unfold alpha250
    rw [le_div_iff₀ hNposR]
    exact hdens
  have heq : (34 : ℝ) * (Sub69MdblBound.Mdbl kf) ^ 4
      = 544 * (Sub69MdblBound.Dd kf) ^ 4 := by
    rw [hMdblEq]; ring
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos (by
        rw [hMdblEq]; linarith [hDdpos]) 4))) hNposR
    linarith [hpos, hdens]
  exact ⟨by rwa [heq] at hα, by exact_mod_cast hSposR⟩

/-- Log key facts at produced scale: `60 ≤ log kf`, `log kf ≤ kf`,
`B237 kf = 1000·log kf + 3000 ≥ 0`. -/
theorem logkf_facts252 {kf : ℕ} (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) :
    60 ≤ Real.log (kf : ℝ) ∧ Real.log (kf : ℝ) ≤ (kf : ℝ)
      ∧ Erdos787Analytic.Sub237HFNum.B237 kf = 1000 * Real.log (kf : ℝ) + 3000 := by
  have hkposR : (0 : ℝ) < (kf : ℝ) := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ 88 := by positivity
    linarith [hk88, h2]
  have hlogge : Real.log ((2 : ℝ) ^ 88) ≤ Real.log (kf : ℝ) :=
    Real.log_le_log (by positivity) hk88
  rw [Real.log_pow] at hlogge
  push_cast at hlogge
  have h60 : 60 ≤ 88 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogle : Real.log (kf : ℝ) ≤ (kf : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hkposR
    linarith [h]
  refine ⟨by linarith [hlogge, h60], hlogle, rfl⟩

/-- **Budgets at produced tuples** for `lam1=lam2=(Dd kf)^C0`, `C0≤200`,
`1≤C`: `hbud0`, `hbud1`, `hbud2` of Sub250 (`FirstMoment247_of_equid250`). -/
theorem budgets_produced252 {C : ℝ} (hC1 : 1 ≤ C) {C0 : ℕ} (hC0 : C0 ≤ 200)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (Sub69MdblBound.Dd kf) ^ C0
        * Real.exp (-(C * (Erdos787Analytic.Sub237HFNum.B237 kf) ^ 12))
        ≤ alpha250 (X''.image f)
      ∧ 4 * (Sub69MdblBound.Dd kf) ^ C0 * (Sub69MdblBound.Dd kf) ^ C0
          * Real.exp (-(C * (Erdos787Analytic.Sub237HFNum.B237 kf) ^ 12))
          ≤ (alpha250 (X''.image f)) ^ 2
      ∧ 2 * (Sub69MdblBound.Dd kf) ^ C0 * (Sub69MdblBound.Dd kf) ^ C0
          ≤ (alpha250 (X''.image f)) ^ 2 * ((X''.image f).card : ℝ) := by
  classical
  have hprod0 := hprod
  obtain ⟨hdata, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hprod
  obtain ⟨hk88, hk2⟩ := Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata
  have hk1 : 1 ≤ kf := by omega
  have hkposR : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  obtain ⟨hlog60, hlogle_kf, hBdef⟩ := logkf_facts252 hk88
  set Dd : ℝ := Sub69MdblBound.Dd kf with hDddef
  set L : ℝ := Real.log (kf : ℝ) with hLdef
  set B : ℝ := Erdos787Analytic.Sub237HFNum.B237 kf with hBdef'
  set S : Finset (ZMod N) := X''.image f with hSdef
  have hDd1 : (1 : ℝ) ≤ Dd := Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Dd := by linarith
  have hlogDd : Real.log Dd ≤ 250 * L + 700 := log_Dd_le252 hk2
  have hlogDdnn : (0 : ℝ) ≤ Real.log Dd := Real.log_nonneg hDd1
  obtain ⟨hαge, hSpos⟩ := alpha_ge252 hprod0
  have hBnn : (0 : ℝ) ≤ B := by
    have h1 : (0 : ℝ) ≤ Erdos787Analytic.Sub237HFNum.B237 kf := by
      rw [← hBdef', hBdef]
      have hLnn : (0 : ℝ) ≤ L := by rw [hLdef]; linarith [hlog60]
      linarith [hLnn]
    exact h1
  have hBge : 1000 * L ≤ B := by
    have h1 : 1000 * L ≤ Erdos787Analytic.Sub237HFNum.B237 kf := by
      rw [← hBdef', hBdef]; linarith
    exact h1
  have hC0R : (C0 : ℝ) ≤ 200 := by exact_mod_cast hC0
  have hC0nn : (0 : ℝ) ≤ (C0 : ℝ) := Nat.cast_nonneg _
  -- `C * B^12 ≥ (1000L)^12`
  have hCBge : (1000 * L) ^ 12 ≤ C * B ^ 12 := by
    calc (1000 * L) ^ 12 ≤ B ^ 12 :=
          pow_le_pow_left₀ (by
            have hLnn : (0 : ℝ) ≤ L := by rw [hLdef]; linarith [hlog60]
            positivity) hBge 12
      _ = 1 * B ^ 12 := (one_mul _).symm
      _ ≤ C * B ^ 12 :=
          mul_le_mul_of_nonneg_right hC1 (pow_nonneg hBnn 12)
  -- key log bound for a product `K0 * Dd^e`: `log(K0*Dd^e) ≤ log K0 + e*(250L+700)`
  have hkey : ∀ (K0 : ℝ) (e : ℕ), 0 < K0 →
      Real.log (K0 * Dd ^ e) ≤ Real.log K0 + (e : ℝ) * (250 * L + 700) := by
    intro K0 e hK0
    rw [Real.log_mul hK0.ne' (pow_pos hDdpos e).ne', Real.log_pow]
    have hmul : (e : ℝ) * Real.log Dd ≤ (e : ℝ) * (250 * L + 700) :=
      mul_le_mul_of_nonneg_left hlogDd (Nat.cast_nonneg _)
    linarith [hmul]
  have hexp_of_log : ∀ (y X : ℝ), 0 < y → Real.log y ≤ X → y ≤ Real.exp X := by
    intro y X hy hlogy
    have h := Real.exp_le_exp.mpr hlogy
    rwa [Real.exp_log hy] at h
  have hαpos : (0 : ℝ) < alpha250 S := by
    have h1 : (0 : ℝ) < 1 / (544 * Dd ^ 4) :=
      div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4))
    exact lt_of_lt_of_le h1 hαge
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hlogbound : ∀ (K0 : ℝ) (e : ℕ), 0 < K0 → K0 ≤ 2000000 → (e : ℝ) ≤ 408 →
      Real.log (K0 * Dd ^ e) ≤ C * B ^ 12 := by
    intro K0 e hK0pos hK0le hele
    refine le_trans (hkey K0 e hK0pos) ?_
    have hlogK0 : Real.log K0 ≤ K0 := log_le_self252 hK0pos
    have hLnn : (0 : ℝ) ≤ L := by rw [hLdef]; linarith [hlog60]
    have hmul : (e : ℝ) * (250 * L + 700) ≤ 408 * (250 * L + 700) :=
      mul_le_mul_of_nonneg_right hele (by linarith [hLnn])
    have hpoly : 2000000 + 408 * (250 * L + 700) ≤ C * B ^ 12 := by
      have h1 : 2000000 + 408 * (250 * L + 700) ≤ 200000 * L + 2000000 := by
        have e1 : 2000000 + 408 * (250 * L + 700) = 2285600 + 102000 * L := by ring
        have h2 : (285600 : ℝ) ≤ 98000 * L := by
          calc (285600 : ℝ) ≤ 98000 * 60 := by norm_num
            _ ≤ 98000 * L := mul_le_mul_of_nonneg_left hlog60 (by norm_num)
        rw [e1]
        linarith [h2]
      exact le_trans h1 (le_trans (poly_le_pow252 hlog60 (by norm_num) (by norm_num)) hCBge)
    linarith [hlogK0, hK0le, hmul, hpoly]
  have hexpbound : ∀ (K0 : ℝ) (e : ℕ), 0 < K0 → K0 ≤ 2000000 → (e : ℝ) ≤ 408 →
      K0 * Dd ^ e ≤ Real.exp (C * B ^ 12) :=
    fun K0 e h1 h2 h3 => hexp_of_log _ _ (mul_pos h1 (pow_pos hDdpos e))
      (hlogbound K0 e h1 h2 h3)
  refine ⟨?_, ?_, ?_⟩
  · -- hbud0: Dd^C0 * exp(-CB^12) ≤ 1/(544Dd^4) ≤ α
    refine le_trans ?_ hαge
    have hy := hexpbound 544 (C0 + 4) (by norm_num) (by norm_num)
      (by push_cast; linarith [hC0R])
    rw [Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (mul_pos (by norm_num) (pow_pos hDdpos 4))]
    have heq : Dd ^ C0 * (544 * Dd ^ 4) = 544 * Dd ^ (C0 + 4) := by
      rw [pow_add Dd C0 4]; ring
    rw [heq, one_mul]
    exact hy
  · -- hbud1: 4·Dd^{2C0}·exp(-CB^12) ≤ (1/(544Dd^4))² ≤ α²
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hαge 2)
    have hy := hexpbound (4 * 544 ^ 2) ((C0 + C0) + 8) (by norm_num) (by norm_num)
      (by push_cast; linarith [hC0R])
    have heqR : (1 / (544 * Dd ^ 4)) ^ 2 = 1 / (544 ^ 2 * Dd ^ 8) := by
      rw [div_pow, one_pow, mul_pow, ← pow_mul]
    rw [heqR, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _)
        (mul_pos (pow_pos (by norm_num) 2) (pow_pos hDdpos 8))]
    have heq : (4 * Dd ^ C0 * Dd ^ C0) * (544 ^ 2 * Dd ^ 8)
        = (4 * 544 ^ 2) * Dd ^ ((C0 + C0) + 8) := by
      rw [pow_add Dd (C0 + C0) 8, pow_add Dd C0 C0]; ring
    rw [heq, one_mul]
    exact hy
  · -- hbud2: 2·Dd^{2C0} ≤ (1/(544Dd^4))²·|S| ≤ α²|S|, using |S|≥exp(kf^13/2048)
    have hα2 : (1 / (544 * Dd ^ 4)) ^ 2 ≤ (alpha250 S) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hαge 2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hα2 (Nat.cast_nonneg _))
    have hlogS := Erdos787Analytic.Sub227ProducedScale.log_card_ge_produced227 hprod0
    have hSgeExp : Real.exp ((kf : ℝ) ^ 13 / 2048) ≤ (S.card : ℝ) := by
      have h := Real.exp_le_exp.mpr hlogS
      rwa [Real.exp_log hSposR] at h
    have h12 : (2 : ℝ) ^ 30 ≤ (kf : ℝ) ^ 12 := by
      calc (2 : ℝ) ^ 30 ≤ (2 : ℝ) ^ 1056 :=
            pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ 88) ^ 12 := by rw [← pow_mul]
        _ ≤ (kf : ℝ) ^ 12 := pow_le_pow_left₀ (by positivity) hk88 12
    have hkf13 : 524288 * (kf : ℝ) ≤ (kf : ℝ) ^ 13 / 2048 := by
      calc 524288 * (kf : ℝ) = ((2 : ℝ) ^ 30 / 2048) * (kf : ℝ) := by norm_num
        _ ≤ ((kf : ℝ) ^ 12 / 2048) * (kf : ℝ) :=
            mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right (by norm_num)).mpr h12) hkposR.le
        _ = (kf : ℝ) ^ 13 / 2048 := by ring
    have hlogy : Real.log ((2 * 544 ^ 2) * Dd ^ ((C0 + C0) + 8))
        ≤ (kf : ℝ) ^ 13 / 2048 := by
      refine le_trans (hkey (2 * 544 ^ 2) ((C0 + C0) + 8) (by norm_num)) ?_
      have hlogK0 : Real.log (2 * 544 ^ 2 : ℝ) ≤ 2 * 544 ^ 2 :=
        log_le_self252 (by norm_num)
      have hele : (((C0 + C0) + 8 : ℕ) : ℝ) ≤ 408 := by push_cast; linarith [hC0R]
      have hLnn : (0 : ℝ) ≤ L := by rw [hLdef]; linarith [hlog60]
      have hmul : (((C0 + C0) + 8 : ℕ) : ℝ) * (250 * L + 700)
          ≤ 408 * (250 * L + 700) :=
        mul_le_mul_of_nonneg_right hele (by linarith [hLnn])
      have hlin : Real.log (2 * 544 ^ 2 : ℝ)
            + (((C0 + C0) + 8 : ℕ) : ℝ) * (250 * L + 700)
          ≤ 524288 * (kf : ℝ) := by
        have hK0bound : Real.log (2 * 544 ^ 2 : ℝ) ≤ 591872 := by
          refine le_trans hlogK0 ?_
          norm_num
        have h3 : (102000 : ℝ) * L ≤ 102000 * (kf : ℝ) :=
          mul_le_mul_of_nonneg_left hlogle_kf (by norm_num)
        have h5 : (422288 : ℝ) * L ≤ 422288 * (kf : ℝ) :=
          mul_le_mul_of_nonneg_left hlogle_kf (by norm_num)
        have h4 : (877472 : ℝ) ≤ 422288 * L := by
          calc (877472 : ℝ) ≤ 422288 * 60 := by norm_num
            _ ≤ 422288 * L := mul_le_mul_of_nonneg_left hlog60 (by norm_num)
        have e2 : 591872 + 408 * (250 * L + 700) = 877472 + 102000 * L := by ring
        have hstep : Real.log (2 * 544 ^ 2 : ℝ)
              + (((C0 + C0) + 8 : ℕ) : ℝ) * (250 * L + 700)
            ≤ 591872 + 408 * (250 * L + 700) := add_le_add hK0bound hmul
        rw [e2] at hstep
        linarith [hstep, h3, h4, h5]
      exact le_trans hlin hkf13
    have hy := hexp_of_log ((2 * 544 ^ 2) * Dd ^ ((C0 + C0) + 8))
      ((kf : ℝ) ^ 13 / 2048)
      (mul_pos (by norm_num) (pow_pos hDdpos _)) hlogy
    have hcross : (2 * Dd ^ C0 * Dd ^ C0) * (544 ^ 2 * Dd ^ 8) ≤ (S.card : ℝ) := by
      have heq : (2 * Dd ^ C0 * Dd ^ C0) * (544 ^ 2 * Dd ^ 8)
          = (2 * 544 ^ 2) * Dd ^ ((C0 + C0) + 8) := by
        rw [pow_add Dd (C0 + C0) 8, pow_add Dd C0 C0]; ring
      rw [heq]
      exact le_trans hy hSgeExp
    have hposden : (0 : ℝ) < 544 ^ 2 * Dd ^ 8 :=
      mul_pos (pow_pos (by norm_num) 2) (pow_pos hDdpos 8)
    calc 2 * Dd ^ C0 * Dd ^ C0
        = ((2 * Dd ^ C0 * Dd ^ C0) * (544 ^ 2 * Dd ^ 8)) / (544 ^ 2 * Dd ^ 8) := by
          rw [mul_div_cancel_right₀ _ hposden.ne']
      _ ≤ (S.card : ℝ) / (544 ^ 2 * Dd ^ 8) :=
          (div_le_div_iff_of_pos_right hposden).mpr hcross
      _ = (1 / (544 * Dd ^ 4)) ^ 2 * (S.card : ℝ) := by
          rw [div_pow, one_pow, mul_pow, ← pow_mul]; ring

/-- **Scale236 at produced tuples modulo `UniformInt252 (Dd kf)^C0`**
(`C0≤200`, `1≤C`, budget `hkfBig` as in Sub250): composition of §2 (§3
budgets) with Sub250 `Scale236_produced_of_250inputs`, giving
`FirstMoment247`+`hBig237` along the way. -/
theorem Scale236_of_uniform252 {C : ℝ} (hC : 0 < C) (hC1 : 1 ≤ C)
    {C0 : ℕ} (hC0 : C0 ≤ 200)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (Erdos787Analytic.Sub237HFNum.B237 kf
        + C * (Erdos787Analytic.Sub237HFNum.B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hU : UniformInt252 X'' ((Sub69MdblBound.Dd kf) ^ C0)) :
    Erdos787Analytic.Sub237HFNum.Scale236 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) C := by
  have hprod0 := hprod
  obtain ⟨hdata, _, _, _, _, _, _, _, _, _, _, hf, _, _, _, _⟩ := hprod
  have hk1 : 1 ≤ kf := by
    have hk2 : 2 ≤ kf :=
      (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata).2
    omega
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hk1)
  have hlampos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ C0 := pow_pos hDdpos C0
  obtain ⟨hbud0, hbud1, hbud2⟩ := budgets_produced252 hC1 hC0 hprod0
  exact Scale236_produced_of_250inputs hC hkfBig hprod0 hlampos hlampos
    (MainTerm250_of_uniform252 hf hU) (FibrePair250_of_uniform252 hf hU)
    hbud0 hbud1 hbud2

/-! ## §4. All-tuples square identity, Jensen main term, conditional GapFibre

`sum_card_sq_all_eq252`: `Σ_{y∈U^k}|E_y∩U|² = Σ_{a,b∈U}|U∩E_a∩E_b|^k`.
`pairSet_pow252`: under the uniform modular lemma,
`pairSet(U)^{2k} ≤ lamU^k·|U|^{3k-2}·Σ_{y∈U^k}|E_y∩U|²`.
`GapFibre250loss_of_uniform252`: `GapFibre250loss lamGap S` under
`UniformInt252`-transferred uniform lemma plus two explicit hypotheses:
`hBad252` (`2·BadSq ≤ Σ_all`, bad-square mass at most half the all-tuples
mass) and `hNum252` (the resulting domination).  Neither follows from
`midRep(U)>|S|` alone: `hBad252` is a genuine equidistribution input for
bad tuples, and `hNum252` at `lamGap=(Dd kf)^{O(1)}` needs
`pairSet(U)^{2k}` to dominate `|U|^{4k}`-scale terms, i.e. main-term
precision for the gap fibre `U` itself. -/

/-- **All-tuples square identity**:
`Σ_{y∈U^k}|E_y∩U|² = Σ_{a,b∈U}|U∩E_a∩E_b|^k` (`U⊆S`). -/
theorem sum_card_sq_all_eq252 {N : ℕ} [NeZero N] {S U : Finset (ZMod N)}
    (hUS : U ⊆ S) (k : ℕ) :
    (∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
        ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ) ^ 2)
      = ∑ a ∈ U, ∑ b ∈ U,
          ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)) ^ k := by
  classical
  have hcard1 : ∀ y : Fin k → ZMod N,
      ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ)
        = ∑ a ∈ U, (if a ∈ Sub38ExtensionEnergy.extSet38 S k y then (1 : ℝ) else 0) := by
    intro y
    have hfilter : U.filter (fun a => a ∈ Sub38ExtensionEnergy.extSet38 S k y)
        = Sub38ExtensionEnergy.extSet38 S k y ∩ U := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    calc ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ)
        = (((U.filter (fun a => a ∈ Sub38ExtensionEnergy.extSet38 S k y)).card : ℕ) : ℝ) := by
          rw [hfilter]
      _ = ∑ a ∈ U, (if a ∈ Sub38ExtensionEnergy.extSet38 S k y then (1 : ℝ) else 0) := by
          rw [Finset.card_filter]
          push_cast
          rfl
  have hterm : ∀ y : Fin k → ZMod N,
      ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ) ^ 2
        = ∑ a ∈ U, ∑ b ∈ U,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S k y
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y) then (1 : ℝ) else 0) := by
    intro y
    rw [hcard1 y, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases ha : a ∈ Sub38ExtensionEnergy.extSet38 S k y <;>
      by_cases hb : b ∈ Sub38ExtensionEnergy.extSet38 S k y <;>
      simp [ha, hb]
  have hinner : ∀ a ∈ U, ∀ b ∈ U,
      (∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
          (if (a ∈ Sub38ExtensionEnergy.extSet38 S k y
              ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y) then (1 : ℝ) else 0))
        = ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)) ^ k := by
    intro a haU b hbU
    have hfiltereq : (Fintype.piFinset (fun _ : Fin k => U)).filter
          (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S k y
            ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y)
        = Fintype.piFinset
            (fun _ : Fin k => (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)) := by
      ext y
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hyU, haE, hbE⟩
        rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS] at haE hbE
        intro j
        refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hyU j, ?_⟩, ?_⟩
        · rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
          exact ⟨hUS (hyU j), fun _ => by rw [add_comm]; exact haE.2 j⟩
        · rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
          exact ⟨hUS (hyU j), fun _ => by rw [add_comm]; exact hbE.2 j⟩
      · intro hy
        have haE : a ∈ Sub38ExtensionEnergy.extSet38 S k y := by
          rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
          refine ⟨hUS haU, fun j => ?_⟩
          have hmem := (Finset.mem_inter.mp (hy j)).1
          have hmem2 := (Finset.mem_inter.mp hmem).2
          have h := ((Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS).mp hmem2).2 0
          rwa [add_comm] at h
        have hbE : b ∈ Sub38ExtensionEnergy.extSet38 S k y := by
          rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
          refine ⟨hUS hbU, fun j => ?_⟩
          have hmem := (Finset.mem_inter.mp (hy j)).2
          have h := ((Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS).mp hmem).2 0
          rwa [add_comm] at h
        exact ⟨fun j => (Finset.mem_inter.mp (Finset.mem_inter.mp (hy j)).1).1, haE, hbE⟩
    calc (∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S k y
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y) then (1 : ℝ) else 0))
        = ((((Fintype.piFinset (fun _ : Fin k => U)).filter
              (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S k y
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y)).card : ℕ) : ℝ) := by
            rw [Finset.card_filter]
            push_cast
            rfl
      _ = ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)) ^ k := by
            rw [hfiltereq, Fintype.card_piFinset]
            push_cast
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
          ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ) ^ 2)
      = ∑ y ∈ Fintype.piFinset (fun _ : Fin k => U), ∑ a ∈ U, ∑ b ∈ U,
          (if (a ∈ Sub38ExtensionEnergy.extSet38 S k y
              ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y) then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun y _ => hterm y)
    _ = ∑ a ∈ U, ∑ y ∈ Fintype.piFinset (fun _ : Fin k => U), ∑ b ∈ U,
          (if (a ∈ Sub38ExtensionEnergy.extSet38 S k y
              ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y) then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ a ∈ U, ∑ b ∈ U, ∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
          (if (a ∈ Sub38ExtensionEnergy.extSet38 S k y
              ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y) then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a ∈ U, ∑ b ∈ U,
          ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)) ^ k :=
        Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hinner a ha b hb))

/-- **Jensen main term under the uniform modular lemma**:
`pairSet(U)^{2k} ≤ lamU^k·|U|^{3k-2}·Σ_{y∈U^k}|E_y∩U|²` (`U⊆S`, `1≤k`,
`0≤lamU`, uniform lemma for all `V⊆S`). -/
theorem pairSet_pow252 {N : ℕ} [NeZero N] {S U : Finset (ZMod N)}
    (hUS : U ⊆ S) {k : ℕ} (hk : 1 ≤ k) {lamU : ℝ} (hlamU : 0 ≤ lamU)
    (hUnif : ∀ V ⊆ S, (V.card : ℝ) ^ 2 ≤ lamU * pairSet241c S V) :
    (pairSet241c S U) ^ (2 * k)
      ≤ lamU ^ k * (U.card : ℝ) ^ (3 * k - 2)
        * ∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
            ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ) ^ 2 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hWsub : ∀ a : ZMod N, (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)) ⊆ S :=
    fun a => Finset.Subset.trans Finset.inter_subset_left hUS
  have hstep1 : ∀ b ∈ U, pairSet241c S (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))
      ≤ ∑ a ∈ U, ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
          ∩ (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℝ)) := by
    intro b _
    calc pairSet241c S (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))
        = ∑ a ∈ (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)),
            ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)) :=
          (sum_inter_Ecard_eq_pairSet241c (hWsub b)).symm
      _ = ∑ a ∈ (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)),
            ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
              ∩ (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℝ)) := by
          apply Finset.sum_congr rfl
          intro a _
          have heq : (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))
                ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
              = (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
                ∩ (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)) := by
            ext x
            simp only [Finset.mem_inter]
            tauto
          rw [heq]
      _ ≤ ∑ a ∈ U, ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
            ∩ (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
            (fun a _ _ => Nat.cast_nonneg _)
  have hstep2 : ∀ b ∈ U,
      (pairSet241c S (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))) ^ (m + 1)
        ≤ (U.card : ℝ) ^ m * ∑ a ∈ U,
            ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
              ∩ (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℝ)) ^ (m + 1) := by
    intro b hb
    have hJ := Erdos787Analytic.Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214 U
      (fun a => ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
        ∩ (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℝ)))
      (fun _ _ => Nat.cast_nonneg _) m
    exact le_trans (pow_le_pow_left₀ (pairSet241c_nonneg250 S _) (hstep1 b hb) (m + 1)) hJ
  have hid2 : (∑ y ∈ Fintype.piFinset (fun _ : Fin (m + 1) => U),
        ((Sub38ExtensionEnergy.extSet38 S (m + 1) y ∩ U).card : ℝ) ^ 2)
      = ∑ b ∈ U, ∑ a ∈ U,
          ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
            ∩ (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℝ)) ^ (m + 1) := by
    rw [sum_card_sq_all_eq252 hUS (m + 1), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    have heq : (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)
        = (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
          ∩ (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)) := by
      ext x
      simp only [Finset.mem_inter]
      tauto
    rw [heq]
  have hstep2sum : (∑ b ∈ U,
        (pairSet241c S (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))) ^ (m + 1))
      ≤ (U.card : ℝ) ^ m * ∑ y ∈ Fintype.piFinset (fun _ : Fin (m + 1) => U),
          ((Sub38ExtensionEnergy.extSet38 S (m + 1) y ∩ U).card : ℝ) ^ 2 := by
    calc (∑ b ∈ U, (pairSet241c S (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))) ^ (m + 1))
        ≤ ∑ b ∈ U, (U.card : ℝ) ^ m * ∑ a ∈ U,
            ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
              ∩ (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℝ)) ^ (m + 1) :=
          Finset.sum_le_sum hstep2
      _ = (U.card : ℝ) ^ m * ∑ b ∈ U, ∑ a ∈ U,
            ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
              ∩ (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℝ)) ^ (m + 1) := by
          rw [Finset.mul_sum]
      _ = (U.card : ℝ) ^ m * ∑ y ∈ Fintype.piFinset (fun _ : Fin (m + 1) => U),
            ((Sub38ExtensionEnergy.extSet38 S (m + 1) y ∩ U).card : ℝ) ^ 2 := by
          rw [hid2]
  have hstep3 : (∑ b ∈ U,
        (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)) ^ (2 * (m + 1)))
      ≤ lamU ^ (m + 1) * ∑ b ∈ U,
          (pairSet241c S (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))) ^ (m + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    have hper : ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)) ^ 2) ^ (m + 1)
        ≤ lamU ^ (m + 1)
          * (pairSet241c S (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))) ^ (m + 1) := by
      have h := pow_le_pow_left₀ (sq_nonneg (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)))
        (hUnif _ (hWsub b)) (m + 1)
      rwa [mul_pow] at h
    have e : (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)) ^ (2 * (m + 1))
        = ((((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)) ^ 2) ^ (m + 1) := by
      rw [← pow_mul]
    rw [e]
    exact hper
  have hstep4 : (pairSet241c S U) ^ (2 * (m + 1))
      ≤ (U.card : ℝ) ^ (2 * m + 1) * ∑ b ∈ U,
          (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)) ^ (2 * (m + 1)) := by
    have hJ := Erdos787Analytic.Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214 U
      (fun b => (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)))
      (fun _ _ => Nat.cast_nonneg _) (2 * m + 1)
    rw [sum_inter_Ecard_eq_pairSet241c hUS] at hJ
    have e1 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    rw [e1] at hJ
    exact hJ
  calc (pairSet241c S U) ^ (2 * (m + 1))
      ≤ (U.card : ℝ) ^ (2 * m + 1) * ∑ b ∈ U,
          (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)) ^ (2 * (m + 1)) :=
        hstep4
    _ ≤ (U.card : ℝ) ^ (2 * m + 1) * (lamU ^ (m + 1) * ∑ b ∈ U,
          (pairSet241c S (U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hstep3 (pow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ (U.card : ℝ) ^ (2 * m + 1) * (lamU ^ (m + 1) * ((U.card : ℝ) ^ m
          * ∑ y ∈ Fintype.piFinset (fun _ : Fin (m + 1) => U),
              ((Sub38ExtensionEnergy.extSet38 S (m + 1) y ∩ U).card : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstep2sum (pow_nonneg hlamU _))
          (pow_nonneg (Nat.cast_nonneg _) _)
    _ = lamU ^ (m + 1) * ((U.card : ℝ) ^ (2 * m + 1) * (U.card : ℝ) ^ m)
          * ∑ y ∈ Fintype.piFinset (fun _ : Fin (m + 1) => U),
              ((Sub38ExtensionEnergy.extSet38 S (m + 1) y ∩ U).card : ℝ) ^ 2 := by ring
    _ = lamU ^ (m + 1) * (U.card : ℝ) ^ (3 * (m + 1) - 2)
          * ∑ y ∈ Fintype.piFinset (fun _ : Fin (m + 1) => U),
              ((Sub38ExtensionEnergy.extSet38 S (m + 1) y ∩ U).card : ℝ) ^ 2 := by
        have e : (2 * m + 1) + m = 3 * (m + 1) - 2 := by omega
        rw [← pow_add, e]

/-- Bad-square mass: `Σ_{y∈U^k∖GT_k}|E_y∩U|²`. -/
noncomputable def BadSq252 {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) (k : ℕ) : ℝ :=
  ∑ y ∈ (Fintype.piFinset (fun _ : Fin k => U)).filter
      (fun y => ¬ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k),
    ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ) ^ 2

/-- All-tuples square sum splits as GT part + bad-square mass. -/
theorem sum_all_sq_eq_GT_add_bad252 {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) (k : ℕ) :
    (∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
        ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ) ^ 2)
      = (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ U),
          ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ) ^ 2)
        + BadSq252 S U k := by
  classical
  have hset : (Fintype.piFinset (fun _ : Fin k => U)).filter
        (fun y => y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k)
      = (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
          (fun y => ∀ j, y j ∈ U) := by
    ext y
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have h := Finset.sum_filter_add_sum_filter_not
    (Fintype.piFinset (fun _ : Fin k => U))
    (fun y => y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k)
    (fun y => ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ) ^ 2)
  rw [hset] at h
  unfold BadSq252
  exact h.symm

/-- **GapFibre250loss modulo uniform lemma + `hBad252` + `hNum252`**:
`GapFibre250loss lamGap S` at gap pairs, via `pairSet_pow252` (main term),
`hBad252` (`2·BadSq ≤ Σ_all`, bad-square mass at most half), termwise
uniform bound on `GT` fibres, crude `F_k ≤ |S||U|^k`, and the explicit
domination `hNum252`.  The two hypotheses are the exact remaining inputs;
neither follows from `midRep(U)>|S|` alone. -/
theorem GapFibre250loss_of_uniform252 {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hSpos : 0 < S.card) (hNodd : Odd N)
    {lamU lamGap : ℝ} (hlamU : 0 < lamU) (hlamGap : 0 ≤ lamGap)
    (hUnif : ∀ V ⊆ S, (V.card : ℝ) ^ 2 ≤ lamU * pairSet241c S V)
    (hBad : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      ∀ k : ℕ, 1 ≤ k → k < kf →
        (S.card : ℝ) < Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) →
        2 * BadSq252 S (Tfin225 S p.1 p.2) k
          ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin k => Tfin225 S p.1 p.2),
              ((Sub38ExtensionEnergy.extSet38 S k y ∩ Tfin225 S p.1 p.2).card : ℝ) ^ 2)
    (hNum : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      ∀ k : ℕ, 1 ≤ k → k < kf →
        (S.card : ℝ) < Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) →
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
            * ((S.card : ℝ) * ((Tfin225 S p.1 p.2).card : ℝ) ^ k)
            * (lamU ^ k * ((Tfin225 S p.1 p.2).card : ℝ) ^ (3 * k - 2)) * (2 * lamU)
          ≤ lamGap * (S.card : ℝ) * (pairSet241c S (Tfin225 S p.1 p.2)) ^ (2 * k)) :
    GapFibre250loss (kf := kf) lamGap S := by
  classical
  unfold GapFibre250loss
  intro p hp k hk1 hkf hgap
  set T : Finset (ZMod N) := Tfin225 S p.1 p.2 with hTdef
  have hTS : T ⊆ S := fun x hx => ((mem_Tfin225 S p.1 p.2 x).mp hx).1
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hTpos : 0 < T.card := by
    have h := card_sq_gt_of_midRep_gt247 hNodd hgap
    by_contra hc
    have hT0 : T.card = 0 := by omega
    have hT0R : (T.card : ℝ) = 0 := by exact_mod_cast hT0
    rw [hT0R] at h
    simp at h
    linarith [hSposR, h]
  have hTposR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
  set Dall : ℝ := ∑ y ∈ Fintype.piFinset (fun _ : Fin k => T),
    ((Sub38ExtensionEnergy.extSet38 S k y ∩ T).card : ℝ) ^ 2 with hDalldef
  set Dgt : ℝ := ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
      (fun y => ∀ j, y j ∈ T),
    ((Sub38ExtensionEnergy.extSet38 S k y ∩ T).card : ℝ) ^ 2 with hDgtdef
  have hsplit : Dall = Dgt + BadSq252 S T k := sum_all_sq_eq_GT_add_bad252 S T k
  have hBadk : 2 * BadSq252 S T k ≤ Dall := hBad p hp k hk1 hkf hgap
  have hAll_le : Dall ≤ 2 * Dgt := by linarith [hsplit, hBadk]
  have hmain : (pairSet241c S T) ^ (2 * k)
      ≤ lamU ^ k * (T.card : ℝ) ^ (3 * k - 2) * Dall :=
    pairSet_pow252 hTS hk1 hlamU.le hUnif
  have hGTle : Dgt ≤ lamU * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
        (fun y => ∀ j, y j ∈ T),
      pairSet241c S (Sub38ExtensionEnergy.extSet38 S k y ∩ T) := by
    calc Dgt ≤ ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ T),
          lamU * pairSet241c S (Sub38ExtensionEnergy.extSet38 S k y ∩ T) := by
          apply Finset.sum_le_sum
          intro y _
          exact hUnif _
            (Finset.Subset.trans Finset.inter_subset_left
              (Sub38ExtensionEnergy.extSet38_subset S k y))
      _ = lamU * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ T),
          pairSet241c S (Sub38ExtensionEnergy.extSet38 S k y ∩ T) := by
          rw [Finset.mul_sum]
  set D : ℝ := lamU ^ k * (T.card : ℝ) ^ (3 * k - 2) * (2 * lamU) with hDdef
  have hDpos : (0 : ℝ) < D :=
    mul_pos (mul_pos (pow_pos hlamU k) (pow_pos hTposR _))
      (mul_pos (by norm_num) hlamU)
  have hnn1 : (0 : ℝ) ≤ lamU ^ k * (T.card : ℝ) ^ (3 * k - 2) :=
    mul_nonneg (pow_nonneg hlamU.le _) (pow_nonneg hTposR.le _)
  have hSigmaD : (pairSet241c S T) ^ (2 * k)
      ≤ (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
          (fun y => ∀ j, y j ∈ T),
        pairSet241c S (Sub38ExtensionEnergy.extSet38 S k y ∩ T)) * D := by
    calc (pairSet241c S T) ^ (2 * k)
        ≤ lamU ^ k * (T.card : ℝ) ^ (3 * k - 2) * Dall := hmain
      _ ≤ lamU ^ k * (T.card : ℝ) ^ (3 * k - 2) * (2 * Dgt) :=
          mul_le_mul_of_nonneg_left hAll_le hnn1
      _ ≤ lamU ^ k * (T.card : ℝ) ^ (3 * k - 2) * (2 * (lamU
            * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
                (fun y => ∀ j, y j ∈ T),
              pairSet241c S (Sub38ExtensionEnergy.extSet38 S k y ∩ T))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hGTle (by norm_num)) hnn1
      _ = (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ T),
          pairSet241c S (Sub38ExtensionEnergy.extSet38 S k y ∩ T)) * D := by
          rw [hDdef]; ring
  have hFk : Fmass231 S k T ≤ (S.card : ℝ) * (T.card : ℝ) ^ k :=
    Fmass_le_card_pow241c S T k
  have hmidnn : (0 : ℝ) ≤ Sub44Propagation.midRepSum44 T :=
    Erdos787Analytic.Sub235CliqueKM.midRepSum44_nonneg235 T
  have hNumk : Sub44Propagation.midRepSum44 T
        * ((S.card : ℝ) * (T.card : ℝ) ^ k)
        * (lamU ^ k * (T.card : ℝ) ^ (3 * k - 2)) * (2 * lamU)
      ≤ lamGap * (S.card : ℝ) * (pairSet241c S T) ^ (2 * k) :=
    hNum p hp k hk1 hkf hgap
  have hkey : (Sub44Propagation.midRepSum44 T * Fmass231 S k T) * D
      ≤ (lamGap * (S.card : ℝ)
          * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
              (fun y => ∀ j, y j ∈ T),
            pairSet241c S (Sub38ExtensionEnergy.extSet38 S k y ∩ T)) * D := by
    calc (Sub44Propagation.midRepSum44 T * Fmass231 S k T) * D
        ≤ (Sub44Propagation.midRepSum44 T
            * ((S.card : ℝ) * (T.card : ℝ) ^ k)) * D :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hFk hmidnn) hDpos.le
      _ = Sub44Propagation.midRepSum44 T
            * ((S.card : ℝ) * (T.card : ℝ) ^ k)
            * (lamU ^ k * (T.card : ℝ) ^ (3 * k - 2)) * (2 * lamU) := by
          rw [hDdef]; ring
      _ ≤ lamGap * (S.card : ℝ) * (pairSet241c S T) ^ (2 * k) := hNumk
      _ ≤ (lamGap * (S.card : ℝ)
            * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
                (fun y => ∀ j, y j ∈ T),
              pairSet241c S (Sub38ExtensionEnergy.extSet38 S k y ∩ T)) * D := by
          have h := mul_le_mul_of_nonneg_left hSigmaD
            (mul_nonneg hlamGap hSposR.le)
          have e : (lamGap * (S.card : ℝ)
                * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
                    (fun y => ∀ j, y j ∈ T),
                  pairSet241c S (Sub38ExtensionEnergy.extSet38 S k y ∩ T)) * D
              = (lamGap * (S.card : ℝ))
                * ((∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
                    (fun y => ∀ j, y j ∈ T),
                    pairSet241c S (Sub38ExtensionEnergy.extSet38 S k y ∩ T)) * D) := by
            ring
          rw [e]
          exact h
  exact le_of_mul_le_mul_right hkey hDpos

/-- Produced form of `GapFibre250loss_of_uniform252`: at a produced tuple,
`UniformInt252 X'' lamU` (transferred) + `hBad252` + `hNum252` give
`GapFibre250loss lamGap (X''.image f)`. -/
theorem GapFibre250loss_produced252 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {lamU lamGap : ℝ} (hlamU : 0 < lamU) (hlamGap : 0 ≤ lamGap)
    (hU : UniformInt252 X'' lamU)
    (hBad : ∀ p ∈ ((X''.image f) ×ˢ (X''.image f)).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)),
      ∀ k : ℕ, 1 ≤ k → k < kf →
        (((X''.image f).card : ℝ)
          < Sub44Propagation.midRepSum44 (Tfin225 (X''.image f) p.1 p.2)) →
        2 * BadSq252 (X''.image f) (Tfin225 (X''.image f) p.1 p.2) k
          ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin k => Tfin225 (X''.image f) p.1 p.2),
              ((Sub38ExtensionEnergy.extSet38 (X''.image f) k y
                ∩ Tfin225 (X''.image f) p.1 p.2).card : ℝ) ^ 2)
    (hNum : ∀ p ∈ ((X''.image f) ×ˢ (X''.image f)).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)),
      ∀ k : ℕ, 1 ≤ k → k < kf →
        (((X''.image f).card : ℝ)
          < Sub44Propagation.midRepSum44 (Tfin225 (X''.image f) p.1 p.2)) →
        Sub44Propagation.midRepSum44 (Tfin225 (X''.image f) p.1 p.2)
            * (((X''.image f).card : ℝ) * ((Tfin225 (X''.image f) p.1 p.2).card : ℝ) ^ k)
            * (lamU ^ k * ((Tfin225 (X''.image f) p.1 p.2).card : ℝ) ^ (3 * k - 2)) * (2 * lamU)
          ≤ lamGap * (((X''.image f).card : ℝ))
            * (pairSet241c (X''.image f) (Tfin225 (X''.image f) p.1 p.2)) ^ (2 * k)) :
    GapFibre250loss (kf := kf) lamGap (X''.image f) := by
  have hprod0 := hprod
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _, _, _, hNodd⟩ := hprod
  have hSpos : 0 < (X''.image f).card := (alpha_ge252 hprod0).2
  exact GapFibre250loss_of_uniform252 hSpos hNodd hlamU hlamGap
    (uniformZMod252 hf hU) hBad hNum

/-! ## §5. Exact obstruction: uniform lemma from doubling alone is false

For every fixed `C`, the statement
`∀ X A K, |X+X|≤K|X| → |A|²≤K^C·intPairCount X A` is false.
Counterexample: `X=A=` the image in `ℤ` of a Behrend sphere
`{v : Fin m → Fin t | Σ (v i)² = R}` under base-`2t` encoding, with
`m=3C+6` and `t` large.  Sphere is 3-AP-free (`intPairCount X X = |X|`),
`|X| ≥ t^m/(m·t²+1)`, and doubling ratio `K ≲ 2^m·poly(m,t)` with
`|X| > K^C`.  This kills the doubling/covering route to `UniformInt252`;
it does not meet produced scale (`log|X|≥kf^13/2048` with `K≤Dd kf`), so
produced `MainTerm250/FibrePair250` would need extra structure. -/

/-- Base-`B` digit uniqueness for sums over `Fin m`. -/
theorem digits_eq_of_sum_eq252 : ∀ (m B : ℕ), 2 ≤ B → ∀ a b : Fin m → ℕ,
    (∀ i, a i < B) → (∀ i, b i < B) →
    (∑ i, a i * B ^ (i.val) = ∑ i, b i * B ^ (i.val)) → ∀ i, a i = b i := by
  intro m
  induction m with
  | zero =>
    intro B _hB _a _b _ha _hb _heq i
    exact (Nat.not_lt_zero i.val i.isLt).elim
  | succ m ih =>
    intro B hB a b ha hb heq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at heq
    have hsumB : ∀ f : Fin m → ℕ,
        (∑ i : Fin m, f i * B ^ (i.val + 1)) = B * ∑ i : Fin m, f i * B ^ (i.val) := by
      intro f
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    have haS := hsumB (fun i => a i.succ)
    have hbS := hsumB (fun i => b i.succ)
    rw [haS, hbS] at heq
    have hmod : a 0 % B = b 0 % B := by
      have h := congrArg (fun x : ℕ => x % B) heq
      simpa [Nat.add_mul_mod_self_left] using h
    have h0 : a 0 = b 0 := by
      rwa [Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hmod
    have hS : (∑ i : Fin m, a i.succ * B ^ (i.val))
        = ∑ i : Fin m, b i.succ * B ^ (i.val) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < B)
      rw [h0] at heq
      exact Nat.add_left_cancel heq
    have ih' := ih B hB (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) hS
    intro i
    by_cases hi : i = 0
    · subst hi; exact h0
    · obtain ⟨j, hj⟩ : ∃ j : Fin m, j.succ = i := by
        refine ⟨⟨i.val - 1, by have h := i.isLt; omega⟩, ?_⟩
        apply Fin.ext
        show i.val - 1 + 1 = i.val
        have hi0 : i.val ≠ 0 := by
          intro hv
          apply hi
          apply Fin.ext
          simp [hv]
        omega
      rw [← hj]
      exact ih' j

/-- Base-`2t` encoding of digit vectors `Fin m → Fin t`. -/
def enc252 (m t : ℕ) (v : Fin m → Fin t) : ℕ :=
  ∑ i, (v i).val * (2 * t) ^ (i.val)

/-- Squared norm of a digit vector. -/
def normSq252 (m t : ℕ) (v : Fin m → Fin t) : ℕ :=
  ∑ i, ((v i).val) ^ 2

/-- Crude encoding bound: `enc v ≤ m·t·(2t)^m` (`1≤t`). -/
theorem enc_le252 {m t : ℕ} (ht : 1 ≤ t) (v : Fin m → Fin t) :
    enc252 m t v ≤ m * t * (2 * t) ^ m := by
  unfold enc252
  calc (∑ i, (v i).val * (2 * t) ^ (i.val))
      ≤ ∑ _i : Fin m, t * (2 * t) ^ m := by
        apply Finset.sum_le_sum
        intro i _
        have h1 : (2 * t) ^ (i.val) ≤ (2 * t) ^ m :=
          pow_le_pow_right₀ (by omega) (Nat.le_of_lt i.isLt)
        exact Nat.mul_le_mul (Nat.le_of_lt (v i).isLt) h1
    _ = m * (t * (2 * t) ^ m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp
    _ = m * t * (2 * t) ^ m := by ring

/-- `normSq v ≤ m·t²`. -/
theorem normSq_le252 {m t : ℕ} (v : Fin m → Fin t) :
    normSq252 m t v ≤ m * t ^ 2 := by
  unfold normSq252
  calc (∑ i, ((v i).val) ^ 2) ≤ ∑ _i : Fin m, t ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (Nat.zero_le _) (Nat.le_of_lt (v i).isLt) 2
    _ = m * t ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp

/-- **Sphere existence (pigeonhole)**: for `1≤m`, `1≤t`, some sphere
`{v | normSq v = R}` has `t^m ≤ |sphere|·(m·t²+1)`. -/
theorem exists_sphere252 (m t : ℕ) (_hm : 1 ≤ m) (_ht : 1 ≤ t) :
    ∃ R : ℕ, ∃ V : Finset (Fin m → Fin t),
      (∀ v ∈ V, normSq252 m t v = R) ∧ t ^ m ≤ V.card * (m * t ^ 2 + 1) := by
  classical
  have hcard : (Finset.univ : Finset (Fin m → Fin t)).card = t ^ m := by
    rw [Finset.card_univ]
    simp
  have hmaps : Set.MapsTo (normSq252 m t) ↑(Finset.univ : Finset (Fin m → Fin t))
      ↑(Finset.range (m * t ^ 2 + 1)) := by
    intro v _
    rw [Finset.mem_coe, Finset.mem_range]
    have h := normSq_le252 (m := m) (t := t) v
    omega
  have hfiber : (Finset.univ : Finset (Fin m → Fin t)).card
      = ∑ R ∈ Finset.range (m * t ^ 2 + 1),
          ((Finset.univ.filter (fun v => normSq252 m t v = R)).card) :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hex : ∃ R ∈ Finset.range (m * t ^ 2 + 1),
      t ^ m ≤ ((Finset.univ.filter (fun v => normSq252 m t v = R)).card) * (m * t ^ 2 + 1) := by
    by_contra hcon
    push Not at hcon
    have h0mem : (0 : ℕ) ∈ Finset.range (m * t ^ 2 + 1) := by
      rw [Finset.mem_range]; omega
    have hsum := Finset.sum_lt_sum
      (s := Finset.range (m * t ^ 2 + 1))
      (f := fun R => ((Finset.univ.filter (fun v => normSq252 m t v = R)).card) * (m * t ^ 2 + 1))
      (g := fun _ => t ^ m)
      (fun R hR => (hcon R hR).le) ⟨0, h0mem, hcon 0 h0mem⟩
    have e1 : (∑ R ∈ Finset.range (m * t ^ 2 + 1),
          ((Finset.univ.filter (fun v => normSq252 m t v = R)).card) * (m * t ^ 2 + 1))
        = (m * t ^ 2 + 1) * t ^ m := by
      rw [← Finset.sum_mul, ← hfiber, hcard]
      ring
    have e2 : (∑ _R ∈ Finset.range (m * t ^ 2 + 1), t ^ m) = (m * t ^ 2 + 1) * t ^ m := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp [mul_comm]
    rw [e1, e2] at hsum
    exact lt_irrefl _ hsum
  obtain ⟨R, _hRrange, hRcard⟩ := hex
  exact ⟨R, Finset.univ.filter (fun v => normSq252 m t v = R),
    fun v hv => (Finset.mem_filter.mp hv).2, hRcard⟩

/-- Encoding is injective on digit vectors (`1≤t`). -/
theorem enc_injOn252 {m t : ℕ} (ht : 1 ≤ t) (V : Finset (Fin m → Fin t)) :
    Set.InjOn (enc252 m t) ↑V := by
  intro v _ w _ h
  funext i
  apply Fin.ext
  have h' : (∑ i, (v i).val * (2 * t) ^ (i.val))
      = ∑ i, (w i).val * (2 * t) ^ (i.val) := h
  exact digits_eq_of_sum_eq252 m (2 * t) (by omega)
    (fun i => (v i).val) (fun i => (w i).val)
    (fun i => lt_of_lt_of_le (v i).isLt (by omega))
    (fun i => lt_of_lt_of_le (w i).isLt (by omega)) h' i

/-- **Sphere is 3-AP-free at digit level**: if `u,w,v` lie on a common
sphere `normSq = R` and `enc u + enc w = 2·enc v` (in `ℕ`), then `u = v`
(digitwise no carries in base `2t`, then strict convexity of the sphere). -/
theorem sphere_apfree252 {m t : ℕ} (ht : 1 ≤ t) {R : ℕ} {V : Finset (Fin m → Fin t)}
    (hV : ∀ v ∈ V, normSq252 m t v = R) {u w v : Fin m → Fin t}
    (hu : u ∈ V) (hw : w ∈ V) (hv : v ∈ V)
    (h : enc252 m t u + enc252 m t w = 2 * enc252 m t v) : u = v := by
  classical
  have hdig : ∀ i, (u i).val + (w i).val = 2 * (v i).val := by
    have hsum1 : (∑ i, ((u i).val + (w i).val) * (2 * t) ^ (i.val))
        = enc252 m t u + enc252 m t w := by
      unfold enc252
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hsum2 : (∑ i, (2 * (v i).val) * (2 * t) ^ (i.val))
        = 2 * enc252 m t v := by
      unfold enc252
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h' : (∑ i, ((u i).val + (w i).val) * (2 * t) ^ (i.val))
        = ∑ i, (2 * (v i).val) * (2 * t) ^ (i.val) := by
      rw [hsum1, hsum2]; exact h
    exact digits_eq_of_sum_eq252 m (2 * t) (by omega)
      (fun i => (u i).val + (w i).val) (fun i => 2 * (v i).val)
      (fun i => by have h1 := (u i).isLt; have h2 := (w i).isLt; omega)
      (fun i => by have h1 := (v i).isLt; omega) h'
  have hSu : (∑ i, ((u i).val : ℤ) ^ 2) = (R : ℤ) := by
    have hh := hV u hu
    unfold normSq252 at hh
    exact_mod_cast hh
  have hSw : (∑ i, ((w i).val : ℤ) ^ 2) = (R : ℤ) := by
    have hh := hV w hw
    unfold normSq252 at hh
    exact_mod_cast hh
  have hSv : (∑ i, ((v i).val : ℤ) ^ 2) = (R : ℤ) := by
    have hh := hV v hv
    unfold normSq252 at hh
    exact_mod_cast hh
  have hw2 : ∀ i, ((w i).val : ℤ) = 2 * ((v i).val : ℤ) - ((u i).val : ℤ) := by
    intro i
    have h2 : ((u i).val : ℤ) + ((w i).val : ℤ) = 2 * ((v i).val : ℤ) := by
      exact_mod_cast hdig i
    linarith [h2]
  have hexpW : (∑ i, ((w i).val : ℤ) ^ 2)
      = 4 * (∑ i, ((v i).val : ℤ) ^ 2) - 4 * (∑ i, ((u i).val : ℤ) * ((v i).val : ℤ))
        + (∑ i, ((u i).val : ℤ) ^ 2) := by
    calc (∑ i, ((w i).val : ℤ) ^ 2)
        = ∑ i, (2 * ((v i).val : ℤ) - ((u i).val : ℤ)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hw2 i]
      _ = ∑ i, (4 * (((v i).val : ℤ) ^ 2) - 4 * (((u i).val : ℤ) * ((v i).val : ℤ))
            + ((u i).val : ℤ) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 4 * (∑ i, ((v i).val : ℤ) ^ 2) - 4 * (∑ i, ((u i).val : ℤ) * ((v i).val : ℤ))
            + (∑ i, ((u i).val : ℤ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
  have hSuv : (∑ i, ((u i).val : ℤ) * ((v i).val : ℤ)) = (R : ℤ) := by
    rw [hSv, hSu] at hexpW
    linarith [hexpW, hSw]
  have hdiff0 : (∑ i, (((u i).val : ℤ) - ((v i).val : ℤ)) ^ 2) = 0 := by
    have hexp : (∑ i, (((u i).val : ℤ) - ((v i).val : ℤ)) ^ 2)
        = (∑ i, ((u i).val : ℤ) ^ 2) - 2 * (∑ i, ((u i).val : ℤ) * ((v i).val : ℤ))
          + (∑ i, ((v i).val : ℤ) ^ 2) := by
      calc (∑ i, (((u i).val : ℤ) - ((v i).val : ℤ)) ^ 2)
          = ∑ i, (((u i).val : ℤ) ^ 2 - 2 * (((u i).val : ℤ) * ((v i).val : ℤ))
              + ((v i).val : ℤ) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = (∑ i, ((u i).val : ℤ) ^ 2) - 2 * (∑ i, ((u i).val : ℤ) * ((v i).val : ℤ))
              + (∑ i, ((v i).val : ℤ) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hSu, hSv, hSuv]
    ring
  have hterm0 : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (((u i).val : ℤ) - ((v i).val : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hdiff0
  funext i
  apply Fin.ext
  have h0i := hterm0 i (Finset.mem_univ i)
  have hsub : ((u i).val : ℤ) - ((v i).val : ℤ) = 0 :=
    (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp h0i
  have hcast : ((u i).val : ℤ) = ((v i).val : ℤ) := by linarith [hsub]
  exact_mod_cast hcast

/-- Generic: an AP-free finset `X ⊆ ℤ` has `intPairCount X X = |X|`. -/
theorem intPairCount_self_of_apfree252 {X : Finset ℤ}
    (hAP : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x + z = y + y → x = y) :
    intPairCount X X = (X.card : ℝ) := by
  classical
  unfold intPairCount
  congr 1
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq hpq
      obtain ⟨zp, hzpX, hzp⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).2
      obtain ⟨zq, hzqX, hzq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).2
      have hpz : p.1 = zp :=
        hAP p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1 zp hzpX p.2
          (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2 hzp.symm
      have hqz : q.1 = zq :=
        hAP q.1 (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1 zq hzqX q.2
          (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2 hzq.symm
      have hp2 : p.2 = zp := by linarith [hzp, hpz]
      have hq2 : q.2 = zq := by linarith [hzq, hqz]
      exact Prod.ext hpq (by rw [hp2, hq2, ← hpz, ← hqz]; exact hpq)
  · apply Finset.card_le_card_of_injOn (fun a => (a, a))
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨ha, ha⟩, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    · intro a _ b _ hab
      exact congrArg Prod.fst hab

/-- The encoded sphere in `ℤ` is AP-free. -/
theorem sphere_image_apfree252 {m t : ℕ} (ht : 1 ≤ t) {R : ℕ} {V : Finset (Fin m → Fin t)}
    (hV : ∀ v ∈ V, normSq252 m t v = R) :
    ∀ x ∈ ((V.image (enc252 m t)).image (fun n : ℕ => (n : ℤ))),
      ∀ y ∈ ((V.image (enc252 m t)).image (fun n : ℕ => (n : ℤ))),
      ∀ z ∈ ((V.image (enc252 m t)).image (fun n : ℕ => (n : ℤ))),
        x + z = y + y → x = y := by
  intro x hx y hy z hz hsum
  obtain ⟨nx, hnx, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ny, hny, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨nz, hnz, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨u, huV, rfl⟩ := Finset.mem_image.mp hnx
  obtain ⟨v, hvV, rfl⟩ := Finset.mem_image.mp hny
  obtain ⟨w, hwV, rfl⟩ := Finset.mem_image.mp hnz
  have hnat : enc252 m t u + enc252 m t w = 2 * enc252 m t v := by
    have h2 : ((enc252 m t u : ℕ) : ℤ) + ((enc252 m t w : ℕ) : ℤ)
        = 2 * ((enc252 m t v : ℕ) : ℤ) := by
      linarith [hsum]
    exact_mod_cast h2
  have huv : u = v := sphere_apfree252 ht hV huV hwV hvV hnat
  rw [huv]

/-- Cardinal of the encoded sphere in `ℤ` equals `|V|`. -/
theorem sphere_card252 {m t : ℕ} (ht : 1 ≤ t) (V : Finset (Fin m → Fin t)) :
    (((V.image (enc252 m t)).image (fun n : ℕ => (n : ℤ))).card) = V.card := by
  rw [Finset.card_image_of_injective _ Nat.cast_injective,
    Finset.card_image_of_injOn (enc_injOn252 ht V)]

/-- **Doubling bound for the encoded sphere**: with
`K0 = 3·m·t·2^m·(m·t²+1)`, `|X+X| ≤ K0·|X|` for `X` the encoded sphere
(using `t^m ≤ |V|·(m·t²+1)`). -/
theorem sphere_doubling252 {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    {V : Finset (Fin m → Fin t)} (hcardge : t ^ m ≤ V.card * (m * t ^ 2 + 1)) :
    ((((V.image (enc252 m t)).image (fun n : ℕ => (n : ℤ)))
      + ((V.image (enc252 m t)).image (fun n : ℕ => (n : ℤ)))).card : ℝ)
      ≤ (3 * (m : ℝ) * (t : ℝ) * 2 ^ m * ((m : ℝ) * (t : ℝ) ^ 2 + 1))
        * ((((V.image (enc252 m t)).image (fun n : ℕ => (n : ℤ))).card : ℝ)) := by
  classical
  set Xn : Finset ℕ := V.image (enc252 m t) with hXn
  set X : Finset ℤ := Xn.image (fun n : ℕ => (n : ℤ)) with hX
  have hcardX : X.card = V.card := sphere_card252 ht V
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have htR1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htR : (0 : ℝ) < (t : ℝ) := by linarith
  have hXgeR : (t : ℝ) ^ m ≤ (X.card : ℝ) * ((m : ℝ) * (t : ℝ) ^ 2 + 1) := by
    have hcast : (X.card : ℝ) = (V.card : ℝ) := by exact_mod_cast hcardX
    rw [hcast]
    exact_mod_cast hcardge
  have hsub : X + X ⊆ (Finset.range (2 * m * t * (2 * t) ^ m + 1)).image
      (fun n : ℕ => (n : ℤ)) := by
    intro s hs
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨nx, hnx, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ny, hny, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨u, huV, hu⟩ := Finset.mem_image.mp hnx
    obtain ⟨w, hwV, hw⟩ := Finset.mem_image.mp hny
    have hnxle : nx ≤ m * t * (2 * t) ^ m := by
      rw [← hu]; exact enc_le252 ht u
    have hnyle : ny ≤ m * t * (2 * t) ^ m := by
      rw [← hw]; exact enc_le252 ht w
    refine Finset.mem_image.mpr ⟨nx + ny, ?_, by simp⟩
    have hsumle : nx + ny ≤ 2 * m * t * (2 * t) ^ m := by
      calc nx + ny ≤ (m * t * (2 * t) ^ m) + (m * t * (2 * t) ^ m) :=
            add_le_add hnxle hnyle
        _ = 2 * m * t * (2 * t) ^ m := by ring
    exact Finset.mem_range.mpr (by omega)
  have hcardle : ((X + X).card : ℝ) ≤ 3 * (m : ℝ) * (t : ℝ) * (2 * (t : ℝ)) ^ m := by
    calc ((X + X).card : ℝ)
        ≤ (((Finset.range (2 * m * t * (2 * t) ^ m + 1)).image
            (fun n : ℕ => (n : ℤ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((Finset.range (2 * m * t * (2 * t) ^ m + 1)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
      _ = ((2 * m * t * (2 * t) ^ m + 1 : ℕ) : ℝ) := by
          simp [Finset.card_range]
      _ ≤ 3 * (m : ℝ) * (t : ℝ) * (2 * (t : ℝ)) ^ m := by
          have h1 : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) * (2 * (t : ℝ)) ^ m := by
            have hmt : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) :=
              one_le_mul_of_one_le_of_one_le hmR htR1
            exact one_le_mul_of_one_le_of_one_le hmt
              (one_le_pow₀ (by linarith [htR1] : (1 : ℝ) ≤ 2 * (t : ℝ)))
          have e : ((2 * m * t * (2 * t) ^ m + 1 : ℕ) : ℝ)
              = 2 * ((m : ℝ) * (t : ℝ) * (2 * (t : ℝ)) ^ m) + 1 := by
            push_cast; ring
          rw [e]
          linarith [h1]
  have hKX : 3 * (m : ℝ) * (t : ℝ) * (2 * (t : ℝ)) ^ m
      ≤ (3 * (m : ℝ) * (t : ℝ) * 2 ^ m * ((m : ℝ) * (t : ℝ) ^ 2 + 1)) * (X.card : ℝ) := by
    calc 3 * (m : ℝ) * (t : ℝ) * (2 * (t : ℝ)) ^ m
        = (3 * (m : ℝ) * (t : ℝ) * 2 ^ m) * (t : ℝ) ^ m := by
          rw [mul_pow]; ring
      _ ≤ (3 * (m : ℝ) * (t : ℝ) * 2 ^ m) * ((X.card : ℝ) * ((m : ℝ) * (t : ℝ) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hXgeR (by positivity)
      _ = (3 * (m : ℝ) * (t : ℝ) * 2 ^ m * ((m : ℝ) * (t : ℝ) ^ 2 + 1)) * (X.card : ℝ) := by
          ring
  exact le_trans hcardle hKX

/-- **Exact obstruction**: for every fixed `C`, there are `X ⊆ ℤ` nonempty
and `K` with `|X+X| ≤ K|X|` but `K^C·intPairCount X X < |X|²`
(Behrend sphere, `m=3C+6`, `t` large).  Hence no proof of
`UniformInt252` (with `lam = K^C`) from doubling alone exists. -/
theorem uniform_doubling_false252 (C : ℕ) :
    ∃ X : Finset ℤ, ∃ K : ℝ, X.Nonempty
      ∧ ((X + X).card : ℝ) ≤ K * (X.card : ℝ)
      ∧ K ^ C * intPairCount X X < (X.card : ℝ) ^ 2 := by
  classical
  set m : ℕ := 3 * C + 6 with hmdef
  set B0 : ℕ := (m + 1) * (3 * (m + 1) ^ 2 * 2 ^ m) ^ C with hB0def
  set t : ℕ := B0 + 1 with htdef
  have hm : 1 ≤ m := by omega
  have ht : 1 ≤ t := by omega
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have htR1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htR : (0 : ℝ) < (t : ℝ) := by linarith
  have htne : (t : ℝ) ≠ 0 := htR.ne'
  obtain ⟨R, V, hV, hcardge⟩ := exists_sphere252 m t hm ht
  set X : Finset ℤ := ((V.image (enc252 m t)).image (fun n : ℕ => (n : ℤ))) with hXdef
  set K : ℝ := 3 * (m : ℝ) * (t : ℝ) * 2 ^ m * ((m : ℝ) * (t : ℝ) ^ 2 + 1) with hKdef
  have hcardX : X.card = V.card := sphere_card252 ht V
  have hVpos : 0 < V.card := by
    by_contra hc
    have h0 : V.card = 0 := by omega
    rw [h0] at hcardge
    simp at hcardge
  have hXpos : 0 < X.card := by rw [hcardX]; exact hVpos
  have hXposR : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXpos
  have hXgeR : (t : ℝ) ^ m ≤ (X.card : ℝ) * ((m : ℝ) * (t : ℝ) ^ 2 + 1) := by
    have hcast : (X.card : ℝ) = (V.card : ℝ) := by exact_mod_cast hcardX
    rw [hcast]
    exact_mod_cast hcardge
  have hmt1 : (m : ℝ) * (t : ℝ) ^ 2 + 1 ≤ ((m : ℝ) + 1) * (t : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := one_le_pow₀ htR1
    nlinarith [h1]
  have hXlower : (t : ℝ) ^ (3 * C + 4) / ((m : ℝ) + 1) ≤ (X.card : ℝ) := by
    have e : (t : ℝ) ^ m = (t : ℝ) ^ (3 * C + 4) * (t : ℝ) ^ 2 := by
      rw [← pow_add]
    calc (t : ℝ) ^ (3 * C + 4) / ((m : ℝ) + 1)
        = (t : ℝ) ^ m / (((m : ℝ) + 1) * (t : ℝ) ^ 2) := by
          rw [e, mul_div_mul_right _ _ (pow_ne_zero 2 htne)]
      _ ≤ (t : ℝ) ^ m / ((m : ℝ) * (t : ℝ) ^ 2 + 1) :=
          div_le_div_of_nonneg_left (pow_nonneg htR.le _)
            (by positivity) hmt1
      _ ≤ (X.card : ℝ) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) * (t : ℝ) ^ 2 + 1)]
          exact hXgeR
  have hKnn : (0 : ℝ) ≤ K := by rw [hKdef]; positivity
  have hKupper : K ≤ (3 * ((m : ℝ) + 1) ^ 2 * 2 ^ m) * (t : ℝ) ^ 3 := by
    calc K = 3 * (m : ℝ) * (t : ℝ) * 2 ^ m * ((m : ℝ) * (t : ℝ) ^ 2 + 1) := rfl
      _ ≤ 3 * (m : ℝ) * (t : ℝ) * 2 ^ m * (((m : ℝ) + 1) * (t : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hmt1 (by positivity)
      _ = (3 * ((m : ℝ) + 1) * 2 ^ m * (t : ℝ) ^ 3) * (m : ℝ) := by ring
      _ ≤ (3 * ((m : ℝ) + 1) * 2 ^ m * (t : ℝ) ^ 3) * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hmR]) (by positivity)
      _ = (3 * ((m : ℝ) + 1) ^ 2 * 2 ^ m) * (t : ℝ) ^ 3 := by ring
  have hKpow : K ^ C ≤ (3 * ((m : ℝ) + 1) ^ 2 * 2 ^ m) ^ C * (t : ℝ) ^ (3 * C) := by
    calc K ^ C ≤ ((3 * ((m : ℝ) + 1) ^ 2 * 2 ^ m) * (t : ℝ) ^ 3) ^ C :=
          pow_le_pow_left₀ hKnn hKupper C
      _ = (3 * ((m : ℝ) + 1) ^ 2 * 2 ^ m) ^ C * (t : ℝ) ^ (3 * C) := by
          rw [mul_pow, ← pow_mul]
  have htgt : (3 * ((m : ℝ) + 1) ^ 2 * 2 ^ m) ^ C < (t : ℝ) ^ 4 / ((m : ℝ) + 1) := by
    have eB0 : ((B0 : ℕ) : ℝ)
        = ((m : ℝ) + 1) * (3 * ((m : ℝ) + 1) ^ 2 * 2 ^ m) ^ C := by
      rw [hB0def]; push_cast; ring
    have htR_eq : (t : ℝ) = ((B0 : ℕ) : ℝ) + 1 := by
      rw [htdef]; push_cast; ring
    have ht1 : ((m : ℝ) + 1) * (3 * ((m : ℝ) + 1) ^ 2 * 2 ^ m) ^ C < (t : ℝ) := by
      rw [← eB0, htR_eq]
      have hnn : (0 : ℝ) ≤ ((B0 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [hnn]
    have ht4 : (t : ℝ) ≤ (t : ℝ) ^ 4 := by
      calc (t : ℝ) = (t : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (t : ℝ) ^ 4 := pow_le_pow_right₀ htR1 (by norm_num)
    have hlt : ((m : ℝ) + 1) * (3 * ((m : ℝ) + 1) ^ 2 * 2 ^ m) ^ C < (t : ℝ) ^ 4 :=
      lt_of_lt_of_le ht1 ht4
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1), mul_comm]
    exact hlt
  have hXgt : K ^ C < (X.card : ℝ) := by
    have e3 : (t : ℝ) ^ (3 * C + 4) = (t : ℝ) ^ 4 * (t : ℝ) ^ (3 * C) := by
      rw [← pow_add]
      congr 1
      ring
    calc K ^ C ≤ (3 * ((m : ℝ) + 1) ^ 2 * 2 ^ m) ^ C * (t : ℝ) ^ (3 * C) := hKpow
      _ < ((t : ℝ) ^ 4 / ((m : ℝ) + 1)) * (t : ℝ) ^ (3 * C) :=
          mul_lt_mul_of_pos_right htgt (pow_pos htR _)
      _ = (t : ℝ) ^ (3 * C + 4) / ((m : ℝ) + 1) := by
          rw [e3]; ring
      _ ≤ (X.card : ℝ) := hXlower
  refine ⟨X, K, Finset.card_pos.mp hXpos, sphere_doubling252 hm ht hcardge, ?_⟩
  have hint : intPairCount X X = (X.card : ℝ) :=
    intPairCount_self_of_apfree252 (sphere_image_apfree252 ht hV)
  rw [hint]
  calc K ^ C * (X.card : ℝ) < (X.card : ℝ) * (X.card : ℝ) :=
        mul_lt_mul_of_pos_right hXgt hXposR
    _ = (X.card : ℝ) ^ 2 := by ring

end Erdos787Analytic.Sub252MainTerm

#print axioms Erdos787Analytic.Sub252MainTerm.injOn_of_freiman252
#print axioms Erdos787Analytic.Sub252MainTerm.map_add_eq_of_add_eq252
#print axioms Erdos787Analytic.Sub252MainTerm.pairSet_image_eq_intPairCount252
#print axioms Erdos787Analytic.Sub252MainTerm.pairSet_eq_intPairCount_preimage252
#print axioms Erdos787Analytic.Sub252MainTerm.uniformZMod252
#print axioms Erdos787Analytic.Sub252MainTerm.MainTerm250_of_uniform252
#print axioms Erdos787Analytic.Sub252MainTerm.FibrePair250_of_uniform252
#print axioms Erdos787Analytic.Sub252MainTerm.MainTerm_and_FibrePair_produced252
#print axioms Erdos787Analytic.Sub252MainTerm.log_Dd_le252
#print axioms Erdos787Analytic.Sub252MainTerm.alpha_ge252
#print axioms Erdos787Analytic.Sub252MainTerm.budgets_produced252
#print axioms Erdos787Analytic.Sub252MainTerm.Scale236_of_uniform252
#print axioms Erdos787Analytic.Sub252MainTerm.sum_card_sq_all_eq252
#print axioms Erdos787Analytic.Sub252MainTerm.pairSet_pow252
#print axioms Erdos787Analytic.Sub252MainTerm.sum_all_sq_eq_GT_add_bad252
#print axioms Erdos787Analytic.Sub252MainTerm.GapFibre250loss_of_uniform252
#print axioms Erdos787Analytic.Sub252MainTerm.GapFibre250loss_produced252
#print axioms Erdos787Analytic.Sub252MainTerm.digits_eq_of_sum_eq252
#print axioms Erdos787Analytic.Sub252MainTerm.exists_sphere252
#print axioms Erdos787Analytic.Sub252MainTerm.sphere_apfree252
#print axioms Erdos787Analytic.Sub252MainTerm.intPairCount_self_of_apfree252
#print axioms Erdos787Analytic.Sub252MainTerm.sphere_image_apfree252
#print axioms Erdos787Analytic.Sub252MainTerm.sphere_doubling252
#print axioms Erdos787Analytic.Sub252MainTerm.uniform_doubling_false252
