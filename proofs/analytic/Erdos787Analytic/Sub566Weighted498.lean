import Erdos787Analytic.Sub552Thin
import Erdos787Analytic.Sub503Transfer
import Erdos787Analytic.Sub518Evens
import Erdos787Analytic.Sub537Km492
import Erdos787Analytic.Sub539Equid
import Erdos787Analytic.Sub402WeightedAt
import Erdos787Analytic.Sub370WeightedAt
import Erdos787Analytic.Sub166AssemblyScale

/-!
# Sub498 (scratch): `WeightedAt` via KM/AP dichotomy — exact form, dense-piece
branch proved, stall branch refuted

Scratch only: `C:\Temp\opencode\sub498_weighted.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub566Weighted498`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub498_weighted.lean` (retry once).
No `sorry`/`native_decide`. Never edit `proofs/`.

## Verdict (details in the companion `.md`)

* **Exact form.** `Sub366Bridge.WeightedAt kf` (Sub366Bridge:122-157) is
  *not* an `intPairCount X'' X'' ≥ |X''|²/Lam` bound. At a produced tuple it
  is `AvgPairWeak231` (`§1`, `weightedAt498_iff_avgPair`): for `1 ≤ r < kf`,
  `2·τ(r+1)·#good_r ≤ Σ_{y∈good_r} pair(E_y)/|E_y|` at
  `S = X''.image f`, `K = 8·exp(363·kf)`. Whole-set `intPair` bounds are the
  level-0 (`hp1`) shape, already unconditional via Sub412/Sub366. The
  in-tree sufficient route to `WeightedAt` is `UniformInt252 X'' K`
  (all `A ⊆ X''`) at produced tuples (Sub402 `eventual_weighted287`).
* **Branch (i) proved, correctly normalised** (`dense_piece498`, §4): a
  piece `B ⊆ X''`, `B ⊆ [0,M]`, of density `≥ 1/2` in `[0,M]`, with
  `exp(kf^13/4096) ≤ |B|`, `kf ≥ 2^88`, `log kf ≥ 10^110`, satisfies
  `|B|² ≤ (Dd kf)^198 · intPairCount X'' B`, via
  `Sub552Thin.thin_eliminated495` at `d0 = logb₂((M+1)/|B|) ≤ 1` (dense half
  gives `d0 ≤ 1`, *not* `d0 ≤ 0`); the AP branch is killed by
  `Sub518Evens.no_fullAP_produced489`. Loss upper bound uses *upper*
  bounds `B407 ≤ 10^100`, `Cstep265 ≤ 2000` (Sub552), giving
  `J407·B407 ≤ 10^104` — Sub539's lower bounds `≥ 10^83` are the wrong
  direction for bounding the loss. At the global scale
  `d0 ≤ 800·logb₂ kf` the loss `≈ 10^141·(log kf)^12` never fits
  `(Dd kf)^198` (log ≈ `35838·log kf`); only the dense-piece scale does.
* **Conditional assembly** (`uniformInt498_of_dichotomy`,
  `exists_weightedAt498_of_dichotomy498`, §5): `UniformInt252` at loss `K`,
  hence `∃W, ∀kf ≥ W, WeightedAt kf` (Sub402), follows if every
  `A ⊆ X''` at produced tuples is small (`|A| ≤ (Dd kf)^198`, diagonal
  pairs) or contains a dense large piece as in §4 with mass ratio
  `|A|² ≤ (K/(Dd kf)^198)·|B|²`. That dichotomy is the exact missing
  input; it is *not* supplied by dyadic descent + KM alone (§6).
* **Stall branch refuted as stated** (§6): (a) greedy denser-half path
  densities `≤ 1/2` do not bound all dyadic intervals
  (`greedy_counter498`: explicit 11-point set); density is preserved, not
  doubled (Sub537). (b) The stall inequality
  `intPairCount A A ≥ γ|A|²/4` (γ = ambient density) is false for the
  in-tree Stanley sets (`stanley_gamma_lb_false498`, `m ≥ 8`, dyadic
  container): `intPairCount = |A|` (diagonal only, AP-free) while
  `γ|A|²/4 > |A|`. The prompt's Cauchy step moreover bounds additive
  energy `Σ_c r(c)²`, not `intPairCount = Σ_{c∈X''} r(c)`.
* Density at produced tuples is Sub503's
  `α_S ≥ 1/(17·(Dd kf)^4)` in `ZMod N` (`density17_498`). The integer
  set `X''` itself does not lie in `[0,N]` (the Freiman map `f` is not
  an interval embedding); interval pieces must be taken in `ℤ` and
  transferred by `Sub503Transfer.pair_and_card_transfer486`-type lemmas.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub411ArbitraryBox
open Erdos787Analytic.Sub410Iteration
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub230KMHp1
open scoped Pointwise

namespace Erdos787Analytic.Sub566Weighted498

set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

/-! ## §1. Exact form of `WeightedAt`: the `AvgPairWeak231` fibre bound -/

/-- **`WeightedAt` at produced tuples is `AvgPairWeak231`** (both
directions). Forward is Sub370 `avgPairWeak231_of_weightedAt279`;
backward is definitional (identical antecedents). This is the form
consumed via `Sub488Sub201.weightedFibreBound233_iff_weightedAt483`
(`WeightedFibreBound233 ↔ ∀kf, WeightedAt kf`) and
`Sub488Sub201.g787_lower_bound483`. Note it is *not* a whole-set
`intPairCount X'' X''` bound. -/
theorem weightedAt498_iff_avgPair {kf : ℕ} :
    Sub366Bridge.WeightedAt kf ↔
      ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) := by
  constructor
  · intro hW N instN X Y Y0 Xp X'' d f hprod
    haveI := instN
    exact Sub370WeightedAt.avgPairWeak231_of_weightedAt279 hW hprod
  · intro hAvg X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
      hXpne hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
    haveI := instN
    have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
        X Y Y0 Xp X'' d f :=
      ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
        hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
    exact hAvg hprod r hr1 hrkf

/-- **Density at produced tuples** (`density17_of_produced486`, Sub503):
`α_S ≥ 1/(17·(Dd kf)^4)` for `S = X''.image f ⊆ ZMod N`. This is a
`ZMod N` density; it does not place the integer set `X''` in `[0,N]`. -/
theorem density17_498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ Sub250GapFibre.alpha250 (X''.image f) :=
  (Sub503Transfer.density17_of_produced486 hprod).2

/-! ## §2. Elementary `intPairCount` lemmas -/

/-- Monotonicity of `intPairCount X'' A` in the pair-set argument. -/
theorem intPairCount_mono498 {X'' A B : Finset ℤ} (hB : B ⊆ A) :
    Sub252MainTerm.intPairCount X'' B ≤ Sub252MainTerm.intPairCount X'' A := by
  unfold Sub252MainTerm.intPairCount
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨hB hp.1.1, hB hp.1.2⟩, hp.2⟩

/-- Diagonal lower bound: `|A| ≤ intPairCount X'' A` for `A ⊆ X''`
(pairs `(a,a)`, since `a + a ∈ X''.image (·+·)`). -/
theorem card_le_intPairCount498 {X'' A : Finset ℤ} (hA : A ⊆ X'') :
    (A.card : ℝ) ≤ Sub252MainTerm.intPairCount X'' A := by
  unfold Sub252MainTerm.intPairCount
  have hnat : A.card ≤
      ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ X''.image (fun z => z + z))).card := by
    apply Finset.card_le_card_of_injOn (f := fun a : ℤ => (a, a))
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, ha⟩, Finset.mem_image.mpr ⟨a, hA ha, rfl⟩⟩
    · intro a _ b _ h
      exact congrArg Prod.fst h
  exact_mod_cast hnat

/-- Midpoint triples of `B` are at most `intPairCount X'' B` for
`B ⊆ X''`: a triple `(x,y,z)`, `x+y = 2z`, maps to the pair `(x,y)`
whose sum is a double of `z ∈ X''`; `(x,y)` determines `z`. This is
the `ℤ` form of Sub539 `midCountInt_le_intPair493`. -/
theorem midRepInt_le_intPairCount498 {X'' B : Finset ℤ} (hB : B ⊆ X'') :
    midRepInt B ≤ Sub252MainTerm.intPairCount X'' B := by
  unfold midRepInt Sub252MainTerm.intPairCount
  have hnat : ((B ×ˢ B ×ˢ B).filter
        (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).card ≤
      ((B ×ˢ B).filter (fun p => p.1 + p.2 ∈ X''.image (fun z => z + z))).card := by
    apply Finset.card_le_card_of_injOn (f := fun t : ℤ × ℤ × ℤ => (t.1, t.2.1))
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
      obtain ⟨⟨h1, h2, h3⟩, hsum⟩ := ht
      exact ⟨⟨h1, h2⟩, Finset.mem_image.mpr ⟨t.2.2, hB h3, hsum.symm⟩⟩
    · intro t ht s hs hts
      rw [Finset.mem_coe, Finset.mem_filter] at ht hs
      obtain ⟨_, htsum⟩ := ht
      obtain ⟨_, hssum⟩ := hs
      rw [Prod.mk.injEq] at hts
      obtain ⟨h1, h2⟩ := hts
      have h3 : t.2.2 = s.2.2 := by linarith
      exact Prod.ext h1 (Prod.ext h2 h3)
  exact_mod_cast hnat

/-! ## §3. KM numerics: *upper* bounds (Sub552), threshold `log kf ≥ 10^110` -/

/-- `J407 B407 ≤ 10^104`: from the Sub552 *upper* bounds
`Cstep265 ≤ 2000`, `B407 ≤ 10^100`. (Sub539 proves the lower bounds
`Cstep265 ≥ 700`, `B407 ≥ 10^80`, `J407 B407 ≥ 10^83` — the wrong
direction for upper-bounding the many-triples loss `2^{J·B·(d0+2)^12}`.) -/
theorem J407B407_le498 : J407 B407 ≤ (10 : ℝ) ^ 104 := by
  have hCnn : (0 : ℝ) ≤ Cstep265 :=
    le_trans (by norm_num) Sub539Equid.Cstep_ge493
  have hBnn : (0 : ℝ) ≤ B407 := Sub412KMFinal.B407_nonneg412
  have hmul : (2 * Cstep265 + 1) * B407 ≤ (2 * 2000 + 1) * (10 ^ 100 : ℝ) :=
    mul_le_mul (by linarith [Sub552Thin.Cstep265_le495]) Sub552Thin.B407_le495
      hBnn (by linarith [Sub552Thin.Cstep265_le495, hCnn])
  have hnum : (2 * (2000 : ℝ) + 1) * (10 ^ 100 : ℝ) + 1 ≤ (10 : ℝ) ^ 104 := by
    norm_num
  unfold J407
  linarith [hmul, hnum]

/-- `log 2 ≤ 1`. -/
theorem log_two_le_one498 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- **Loss budget at the dense-piece scale**: for `d0 ≤ 1`,
`J407·B407·(d0+2)^12·log 2 ≤ 198·log(Dd kf)` once `log kf ≥ 10^110`.
Uses `log Mdbl ≥ 181·log kf` (Sub166) for the *lower* bound on
`198·log(Dd kf)`, and the Sub552 *upper* bounds for the loss.
At `d0 ≈ 800·logb₂ kf` the left side is `≳ 10^141·(log kf)^12` and this
fails for every `kf` (see `.md`). -/
theorem km_loss_le498 {kf : ℕ} (hkf1 : 1 ≤ kf)
    (hlogkf : (10 : ℝ) ^ 110 ≤ Real.log (kf : ℝ)) {d0 : ℝ}
    (hd0 : 0 ≤ d0) (hd01 : d0 ≤ 1) :
    (J407 B407) * (d0 + 2) ^ 12 * Real.log 2
      ≤ 198 * Real.log (Sub69MdblBound.Dd kf) := by
  have hkpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hkf1)
  have hL1 : (1 : ℝ) ≤ Real.log (kf : ℝ) :=
    le_trans (by norm_num) hlogkf
  -- Loss `≤ 10^110`.
  have hpow12 : (d0 + 2) ^ 12 ≤ (3 : ℝ) ^ 12 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 12
  have hJnn : (0 : ℝ) ≤ J407 B407 :=
    (Sub410Iteration.J407_pos Sub412KMFinal.B407_nonneg412).le
  have hloss : (J407 B407) * (d0 + 2) ^ 12 * Real.log 2 ≤ (10 : ℝ) ^ 110 := by
    have hstep1 : (J407 B407) * (d0 + 2) ^ 12
        ≤ (10 ^ 104 : ℝ) * ((3 : ℝ) ^ 12) :=
      mul_le_mul J407B407_le498 hpow12 (pow_nonneg (by linarith) 12)
        (by norm_num)
    have hstep2 : (J407 B407) * (d0 + 2) ^ 12 * Real.log 2
        ≤ ((10 ^ 104 : ℝ) * ((3 : ℝ) ^ 12)) * 1 :=
      mul_le_mul hstep1 log_two_le_one498 (Real.log_pos (by norm_num)).le
        (by positivity)
    have hnum : ((10 : ℝ) ^ 104) * ((3 : ℝ) ^ 12) * 1 ≤ (10 : ℝ) ^ 110 := by
      norm_num
    linarith [hstep2, hnum]
  -- Budget `198·log(Dd kf) ≥ 10^110` via `log Mdbl ≥ 181·log kf`.
  have hlogMdbl : (181 : ℝ) * Real.log (kf : ℝ)
      ≤ Real.log (Sub69MdblBound.Mdbl kf) :=
    Sub166AssemblyScale.log_Mdbl_ge_166 hkf1
  have hMdblEq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
  have hlogDd : (181 : ℝ) * Real.log (kf : ℝ) - 1
      ≤ Real.log (Sub69MdblBound.Dd kf) := by
    have h1 : Real.log (Sub69MdblBound.Mdbl kf)
        = Real.log 2 + Real.log (Sub69MdblBound.Dd kf) := by
      rw [hMdblEq, Real.log_mul (by norm_num) hDdpos.ne']
    linarith [hlogMdbl, h1.ge, log_two_le_one498]
  have hbudget : (10 : ℝ) ^ 110
      ≤ 198 * Real.log (Sub69MdblBound.Dd kf) := by
    have h198 : (198 : ℝ) * ((181 : ℝ) * Real.log (kf : ℝ) - 1)
        ≤ 198 * Real.log (Sub69MdblBound.Dd kf) :=
      mul_le_mul_of_nonneg_left hlogDd (by norm_num)
    have hL : (10 : ℝ) ^ 110 ≤ Real.log (kf : ℝ) := hlogkf
    nlinarith [h198, hL, hL1]
  exact le_trans hloss hbudget

/-- Exponentiation of the loss budget: `2^E ≤ (Dd kf)^198`. -/
theorem two_pow_le_Dd198_498 {kf : ℕ} (hkf1 : 1 ≤ kf) {E : ℝ}
    (hE : E * Real.log 2 ≤ 198 * Real.log (Sub69MdblBound.Dd kf)) :
    (2 : ℝ) ^ E ≤ (Sub69MdblBound.Dd kf) ^ 198 := by
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hkf1)
  have hexp := Real.exp_le_exp.mpr hE
  have e : (Sub69MdblBound.Dd kf) ^ 198
      = Real.exp (198 * Real.log (Sub69MdblBound.Dd kf)) := by
    rw [show ((198 : ℝ)) * Real.log (Sub69MdblBound.Dd kf)
        = ((198 : ℕ) : ℝ) * Real.log (Sub69MdblBound.Dd kf) by norm_num,
      Real.exp_nat_mul, Real.exp_log hDdpos]
  rw [e, Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine Real.exp_le_exp.mpr ?_
  rw [mul_comm]
  exact hE

/-! ## §4. Branch (i): dense piece at a produced tuple -/

/-- **Dense-piece bound** (`dense_piece498`): at a produced tuple, a
piece `B ⊆ X''` in `[0,M]` of density `≥ 1/2`, of size
`≥ exp(kf^13/4096)`, with `kf ≥ 2^88` and `log kf ≥ 10^110`, satisfies
`|B|² ≤ (Dd kf)^198 · intPairCount X'' B`.

Proof: `Sub552Thin.thin_eliminated495` on `initA0265 B ⊆ box261 (M+1)`
with `d0 = logb₂((M+1)/|B|) ≤ 1` (density `≥ 1/2` — note `d0 ≤ 1`, not
`d0 ≤ 0`, so `(d0+2)^12 ≤ 3^12`). Many-triples
`2^{-(J·B·(d0+2)^12)}|B|² ≤ midCount = midRepInt B ≤ intPairCount X'' B`
(§2), and `2^{J·B·(d0+2)^12} ≤ (Dd kf)^198` (§3). The AP branch gives a
full length-`2kf` progression in `B ⊆ X''`, killed by
`Sub518Evens.no_fullAP_produced489`. This is a *piece* bound (all-sets
`UniformInt252` needs such a piece inside every `A ⊆ X''`, §5). -/
theorem dense_piece498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    {M : ℕ} {B : Finset ℤ} (hBX : B ⊆ X'')
    (hBsub : B ⊆ Finset.Icc (0 : ℤ) (M : ℤ)) (hBpos : 0 < B.card)
    (hdenshalf : (1 / 2 : ℝ) ≤ (B.card : ℝ) / ((M : ℝ) + 1))
    (hsize : Real.exp ((kf : ℝ) ^ 13 / 4096) ≤ (B.card : ℝ))
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ))
    (hlogkf : (10 : ℝ) ^ 110 ≤ Real.log (kf : ℝ)) :
    (B.card : ℝ) ^ 2
      ≤ (Sub69MdblBound.Dd kf) ^ 198 * Sub252MainTerm.intPairCount X'' B := by
  classical
  have hkf1 : 1 ≤ kf := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 88 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (kf : ℝ) := le_trans h1 hk88
    exact_mod_cast h2
  have hk2 : 2 ≤ kf := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ 88 := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ 88 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ≤ (kf : ℝ) := le_trans h2 hk88
    exact_mod_cast h3
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hkf1)
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBpos
  -- `|B| ≤ M+1`, ratio `≥ 1`.
  have hcardle : (B.card : ℝ) ≤ (M : ℝ) + 1 := by
    have h1 : B.card ≤ (Finset.Icc (0 : ℤ) (M : ℤ)).card :=
      Finset.card_le_card hBsub
    rw [Int.card_Icc] at h1
    have e : ((M : ℤ) + 1 - 0).toNat = M + 1 := by
      have e2 : (M : ℤ) + 1 - 0 = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e2, Int.toNat_natCast]
    rw [e] at h1
    have h1R : (B.card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1R
    exact h1R
  set d0 : ℝ := Real.logb 2 (((M : ℝ) + 1) / (B.card : ℝ)) with hd0def
  have hratio : (0 : ℝ) < ((M : ℝ) + 1) / (B.card : ℝ) := by positivity
  have hratio1 : (1 : ℝ) ≤ ((M : ℝ) + 1) / (B.card : ℝ) :=
    (one_le_div hBposR).mpr hcardle
  have hd0nn : 0 ≤ d0 :=
    Real.logb_nonneg (by norm_num) hratio1
  -- Density `≥ 1/2` gives ratio `≤ 2`, hence `d0 ≤ 1`.
  have hratio2 : ((M : ℝ) + 1) / (B.card : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hBposR]
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hMpos] at hdenshalf
    linarith
  have hd01 : d0 ≤ 1 := by
    have hle : Real.logb 2 (((M : ℝ) + 1) / (B.card : ℝ))
        ≤ Real.logb 2 2 :=
      Real.logb_le_logb_of_le (by norm_num) hratio hratio2
    rw [Real.logb_self_eq_one (by norm_num)] at hle
    exact hle
  have h2d0 : (2 : ℝ) ^ (-d0) = (B.card : ℝ) / ((M : ℝ) + 1) := by
    have hpow : (2 : ℝ) ^ d0 = ((M : ℝ) + 1) / (B.card : ℝ) := by
      rw [hd0def]
      exact Real.rpow_logb (by norm_num) (by norm_num) hratio
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hpow, inv_div]
  have hdens0 : (2 : ℝ) ^ (-d0) ≤
      density261 (initA0265 B) (box261 (fun _ : Fin 1 => M + 1)) := by
    have hboxcard : ((box261 (fun _ : Fin 1 => M + 1)).card : ℝ)
        = (M : ℝ) + 1 := by
      simp [card_box261]
    have heq : density261 (initA0265 B) (box261 (fun _ : Fin 1 => M + 1))
        = (B.card : ℝ) / ((M : ℝ) + 1) := by
      unfold density261
      rw [initA0265_card, hboxcard]
    rw [heq, h2d0]
  have hr0 : ((max 2 1 : ℕ) : ℝ) ≤ 2 := by norm_num
  have hd0le800 : d0 ≤ 800 * Real.logb 2 (kf : ℝ) := by
    have hkf2R : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
    have hlogb1 : (1 : ℝ) ≤ Real.logb 2 (kf : ℝ) := by
      have hle : Real.logb 2 2 ≤ Real.logb 2 (kf : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) hkf2R
      rwa [Real.logb_self_eq_one (by norm_num)] at hle
    linarith [hd01, hlogb1]
  have hA0size : Real.exp ((kf : ℝ) ^ 13 / 4096)
      ≤ ((initA0265 B).card : ℝ) := by
    rw [initA0265_card]
    exact hsize
  rcases Sub552Thin.thin_eliminated495 (kf := kf) (k := kf) (r0 := 1)
      (Ns0 := fun _ : Fin 1 => M + 1) (A0 := initA0265 B) (d0 := d0)
      hk88 hk2 le_rfl hd0nn (initA0265_subset hBsub) hdens0 hr0 hd0le800
      hA0size with hmany | hap
  · -- Many-triples branch.
    rw [initA0265_card, initA0265_midCount] at hmany
    have hmid : (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (B.card : ℝ) ^ 2
        ≤ Sub252MainTerm.intPairCount X'' B :=
      le_trans hmany (midRepInt_le_intPairCount498 hBX)
    set E : ℝ := J407 B407 * (d0 + 2) ^ 12 with hEdef
    have hloss := km_loss_le498 hkf1 hlogkf hd0nn hd01
    have hpow : (2 : ℝ) ^ E ≤ (Sub69MdblBound.Dd kf) ^ 198 :=
      two_pow_le_Dd198_498 hkf1 hloss
    have hcoeffnn : (0 : ℝ)
        ≤ (2 : ℝ) ^ (-E) * (B.card : ℝ) ^ 2 := by positivity
    calc (B.card : ℝ) ^ 2
        = (2 : ℝ) ^ E * ((2 : ℝ) ^ (-E) * (B.card : ℝ) ^ 2) := by
          rw [← mul_assoc, ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
          simp
      _ ≤ (Sub69MdblBound.Dd kf) ^ 198
            * Sub252MainTerm.intPairCount X'' B :=
          mul_le_mul hpow hmid hcoeffnn (pow_nonneg hDdpos.le 198)
  · -- AP branch: pull the Fin-1 progression back to `B ⊆ X''`.
    exfalso
    obtain ⟨a0, d', hd', hAP⟩ := hap
    have hdstep : d' 0 ≠ 0 := by
      intro h0
      apply hd'
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
      rw [hi, h0]
      rfl
    refine Sub518Evens.no_fullAP_produced489 hprod hdstep (x0 := a0 0 - 1)
      (step := d' 0) (N := 2 * kf - 2) (by omega) ?_
    intro j hj
    have hjlt : j < 2 * kf := by omega
    have hmem := hAP j hjlt
    obtain ⟨x, hxB, hxeq⟩ := Finset.mem_image.mp hmem
    have hx0 : x + 1 = a0 0 + (j : ℤ) * (d' 0) := by
      have h0 := congrFun hxeq 0
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at h0
      exact h0
    have hxmem : x = (a0 0 - 1) + (j : ℤ) * (d' 0) := by linarith
    rw [← hxmem]
    exact hBX hxB

/-! ## §5. Conditional assembly: the exact missing dichotomy -/

/-- **Threshold** `W498 := ⌈exp(10^110)⌉₊ + 2^88`: at `kf ≥ W498`,
`log kf ≥ 10^110` and `kf ≥ 2^88` (real cast). -/
noncomputable def W498 : ℕ := ⌈Real.exp ((10 : ℝ) ^ 110)⌉₊ + 2 ^ 88

theorem W498_hyps498 {kf : ℕ} (hkf : W498 ≤ kf) :
    (10 : ℝ) ^ 110 ≤ Real.log (kf : ℝ) ∧ (2 : ℝ) ^ 88 ≤ (kf : ℝ) := by
  have hceil : ⌈Real.exp ((10 : ℝ) ^ 110)⌉₊ ≤ kf :=
    le_trans (Nat.le_add_right _ _) hkf
  have hexple : Real.exp ((10 : ℝ) ^ 110) ≤ (kf : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hlog : (10 : ℝ) ^ 110 ≤ Real.log (kf : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexple
    rwa [Real.log_exp] at h
  have h88nat : 2 ^ 88 ≤ kf := le_trans (Nat.le_add_left _ _) hkf
  have h88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ) := by exact_mod_cast h88nat
  exact ⟨hlog, h88⟩

/-- **Small-or-dense-piece dichotomy ⇒ `UniformInt252` at loss `K`**:
the exact missing input isolated. For every `A ⊆ X''`: either `A` is
small (`|A| ≤ (Dd kf)^198`, closed by diagonal pairs and
`(Dd kf)^198 ≤ K`, Sub402 `Dd_pow_le_K287`), or `A` contains a dense
large piece `B` as in `dense_piece498` with mass ratio
`|A|² ≤ (K/(Dd kf)^198)·|B|²`. Conclusion is `UniformInt252 X'' K`,
the hypothesis of `Sub402WeightedAt.eventual_weighted287`. -/
theorem uniformInt498_of_dichotomy {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ))
    (hlogkf : (10 : ℝ) ^ 110 ≤ Real.log (kf : ℝ))
    (hDich : ∀ A ⊆ X'', (A.card : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 198 ∨
      ∃ (B : Finset ℤ) (M : ℕ), B ⊆ A ∧
        B ⊆ Finset.Icc (0 : ℤ) (M : ℤ) ∧ 0 < B.card ∧
        (1 / 2 : ℝ) ≤ (B.card : ℝ) / ((M : ℝ) + 1) ∧
        Real.exp ((kf : ℝ) ^ 13 / 4096) ≤ (B.card : ℝ) ∧
        (A.card : ℝ) ^ 2 ≤ ((8 * Real.exp (363 * (kf : ℝ)))
          / (Sub69MdblBound.Dd kf) ^ 198) * (B.card : ℝ) ^ 2) :
    Sub252MainTerm.UniformInt252 X'' (8 * Real.exp (363 * (kf : ℝ))) := by
  intro A hA
  have hk2 : 2 ≤ kf := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ 88 := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ 88 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ≤ (kf : ℝ) := le_trans h2 hk88
    exact_mod_cast h3
  have hkf1 : 1 ≤ kf := by omega
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hkf1)
  have hKge : (Sub69MdblBound.Dd kf) ^ 198
      ≤ 8 * Real.exp (363 * (kf : ℝ)) :=
    Sub402WeightedAt.Dd_pow_le_K287 (by norm_num) hk88 hk2
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  rcases hDich A hA with hsmall | hdense
  · calc (A.card : ℝ) ^ 2 = (A.card : ℝ) * (A.card : ℝ) := pow_two _
      _ ≤ (8 * Real.exp (363 * (kf : ℝ)))
            * Sub252MainTerm.intPairCount X'' A :=
          mul_le_mul (le_trans hsmall hKge) (card_le_intPairCount498 hA)
            (Nat.cast_nonneg _) hKpos.le
  · obtain ⟨B, M, hBA, hBsub, hBpos, hdens, hsize, hmass⟩ := hdense
    have hpiece := dense_piece498 hprod (hBA.trans hA) hBsub hBpos hdens
      hsize hk88 hlogkf
    have hmono : Sub252MainTerm.intPairCount X'' B
        ≤ Sub252MainTerm.intPairCount X'' A := intPairCount_mono498 hBA
    have hDd198pos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ 198 :=
      pow_pos hDdpos 198
    calc (A.card : ℝ) ^ 2
        ≤ ((8 * Real.exp (363 * (kf : ℝ))) / (Sub69MdblBound.Dd kf) ^ 198)
            * (B.card : ℝ) ^ 2 := hmass
      _ ≤ ((8 * Real.exp (363 * (kf : ℝ))) / (Sub69MdblBound.Dd kf) ^ 198)
            * ((Sub69MdblBound.Dd kf) ^ 198
              * Sub252MainTerm.intPairCount X'' B) :=
          mul_le_mul_of_nonneg_left hpiece
            (div_nonneg hKpos.le hDd198pos.le)
      _ = (8 * Real.exp (363 * (kf : ℝ)))
            * Sub252MainTerm.intPairCount X'' B := by
          field_simp
      _ ≤ (8 * Real.exp (363 * (kf : ℝ)))
            * Sub252MainTerm.intPairCount X'' A :=
          mul_le_mul_of_nonneg_left hmono hKpos.le

/-- **Eventual `WeightedAt` from the dichotomy at all large scales**:
`∃W, ∀kf ≥ W, WeightedAt kf` with `W = W498`, via §5 and Sub402
`eventual_weighted287`. This is conditional on exactly the named
dichotomy; §6 shows dyadic descent + KM alone do not supply it. -/
theorem exists_weightedAt498_of_dichotomy498
    (hDich : ∀ (kf : ℕ), W498 ≤ kf → ∀ {N : ℕ} [NeZero N]
      {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        ∀ A ⊆ X'', (A.card : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 198 ∨
          ∃ (B : Finset ℤ) (M : ℕ), B ⊆ A ∧
            B ⊆ Finset.Icc (0 : ℤ) (M : ℤ) ∧ 0 < B.card ∧
            (1 / 2 : ℝ) ≤ (B.card : ℝ) / ((M : ℝ) + 1) ∧
            Real.exp ((kf : ℝ) ^ 13 / 4096) ≤ (B.card : ℝ) ∧
            (A.card : ℝ) ^ 2 ≤ ((8 * Real.exp (363 * (kf : ℝ)))
              / (Sub69MdblBound.Dd kf) ^ 198) * (B.card : ℝ) ^ 2) :
    ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf := by
  refine Sub402WeightedAt.eventual_weighted287 (W0 := W498) ?_
  intro kf hkf N instN X Y Y0 Xp X'' d f hprod
  haveI := instN
  obtain ⟨hlogkf, hk88⟩ := W498_hyps498 hkf
  exact uniformInt498_of_dichotomy hprod hk88 hlogkf (hDich kf hkf hprod)

/-! ## §6. Stall-branch obstructions (countermodels) -/

/-- Stanley AP-free, `ℤ` form: `a + b = c + c` with `a,b,c` in
`stanleyInt489 m` forces `a = b` (Sub512 `stanley487_ap_free`).
Hence `intPairCount` on a Stanley set is diagonal-only. -/
theorem stanley_eq_of_add498 {m : ℕ} {a b c : ℤ}
    (ha : a ∈ Sub518Evens.stanleyInt489 m)
    (hb : b ∈ Sub518Evens.stanleyInt489 m)
    (hc : c ∈ Sub518Evens.stanleyInt489 m) (h : a + b = c + c) : a = b := by
  simp only [Sub518Evens.stanleyInt489, Finset.mem_image] at ha hb hc
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨c', hc', rfl⟩ := hc
  have hn0 : a' + b' = c' + c' := by exact_mod_cast h
  have hn : a' + b' = 2 * c' := by omega
  have hab := Sub512Uniform2.stanley487_ap_free ha' hb' hc' hn
  exact_mod_cast hab

/-- `intPairCount` of a Stanley set with itself is at most its
cardinality (diagonal pairs only). -/
theorem intPairCount_stanley_le498 (m : ℕ) :
    Sub252MainTerm.intPairCount (Sub518Evens.stanleyInt489 m)
        (Sub518Evens.stanleyInt489 m)
      ≤ ((Sub518Evens.stanleyInt489 m).card : ℝ) := by
  unfold Sub252MainTerm.intPairCount
  have hnat : (((Sub518Evens.stanleyInt489 m ×ˢ Sub518Evens.stanleyInt489 m).filter
        (fun p => p.1 + p.2 ∈ (Sub518Evens.stanleyInt489 m).image
          (fun z => z + z)))).card
      ≤ (Sub518Evens.stanleyInt489 m).card := by
    apply Finset.card_le_card_of_injOn
      (f := fun p : ℤ × ℤ => p.1)
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨⟨hp1, hp2⟩, hpmem⟩ := hp
      obtain ⟨⟨hq1, hq2⟩, hqmem⟩ := hq
      obtain ⟨cp, hcp, hcpEq⟩ := Finset.mem_image.mp hpmem
      obtain ⟨cq, hcq, hcqEq⟩ := Finset.mem_image.mp hqmem
      have hpdiag : p.1 = p.2 :=
        stanley_eq_of_add498 hp1 hp2 hcp hcpEq.symm
      have hqdiag : q.1 = q.2 :=
        stanley_eq_of_add498 hq1 hq2 hcq hcqEq.symm
      exact Prod.ext hpq (hpdiag.symm.trans (hpq.trans hqdiag))
  exact_mod_cast hnat

/-- **Stall inequality is false** (`stanley_gamma_lb_false498`): for
`m ≥ 8` there is a dyadic container `[0, 2^L)` of the Stanley set
(`3^m ≤ 2^L ≤ 2·3^m`) such that, with `γ = |A|/2^L`,
`intPairCount A A < γ·|A|²/4` — indeed `intPairCount A A ≤ |A|` while
`γ·|A|²/4 ≥ (8/3)^m/8 > 2^m = |A|`. So equidistribution-style stall
hypotheses of the form "densities of dyadic intervals are `≤ 1/2` at
coarse scales, hence `intPair ≥ γ|A|²/4`" cannot hold in general:
the conclusion already fails for AP-free sets of density `γ` in a
dyadic box. (At a produced tuple, extra structure — small doubling
of `Xp` — must exclude Stanley-type pieces; the stated dyadic/KM
strategy does not use it.) -/
theorem stanley_gamma_lb_false498 {m : ℕ} (hm : 8 ≤ m) :
    ∃ L : ℕ, Sub518Evens.stanleyInt489 m
        ⊆ Finset.Ico (0 : ℤ) (((2 ^ L : ℕ)) : ℤ) ∧
      Sub252MainTerm.intPairCount (Sub518Evens.stanleyInt489 m)
          (Sub518Evens.stanleyInt489 m)
        < ((Sub518Evens.stanleyInt489 m).card : ℝ) / ((2 : ℝ) ^ L)
          * ((Sub518Evens.stanleyInt489 m).card : ℝ) ^ 2 / 4 := by
  have h3pos : 0 < 3 ^ m := by positivity
  set L := Nat.log 2 (3 ^ m) + 1 with hLdef
  have hL1 : 3 ^ m ≤ 2 ^ L := by
    have h := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (3 ^ m)
    rw [hLdef]
    exact h.le
  have hL2nat : 2 ^ L ≤ 2 * 3 ^ m := by
    have h := Nat.pow_log_le_self 2 (show 3 ^ m ≠ 0 by positivity)
    rw [hLdef, pow_succ]
    linarith [h]
  have hL2 : (2 : ℝ) ^ L ≤ 2 * (3 : ℝ) ^ m := by
    have h : ((2 ^ L : ℕ) : ℝ) ≤ ((2 * 3 ^ m : ℕ) : ℝ) := by
      exact_mod_cast hL2nat
    push_cast at h
    exact h
  refine ⟨L, ?_, ?_⟩
  · intro x hx
    have hxI := Sub518Evens.stanleyInt489_subset_Icc m hx
    rw [Finset.mem_Icc] at hxI
    rw [Finset.mem_Ico]
    have h3z : (3 : ℤ) ^ m ≤ ((2 ^ L : ℕ) : ℤ) := by
      have h : ((3 ^ m : ℕ) : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) := by exact_mod_cast hL1
      push_cast at h
      exact h
    constructor
    · exact hxI.1
    · have hcast : ((3 ^ m : ℕ) : ℤ) = (3 : ℤ) ^ m := by push_cast; ring
      omega
  · -- `γ·|A|²/4 > |A| ≥ intPairCount A A` for `m ≥ 8`.
    have hcardR : ((Sub518Evens.stanleyInt489 m).card : ℝ) = (2 : ℝ) ^ m := by
      rw [Sub518Evens.stanleyInt489_card]
      push_cast
      ring_nf
    have h43 : (8 : ℝ) < ((4 : ℝ) / 3) ^ m := by
      have h8 : (8 : ℝ) < ((4 : ℝ) / 3) ^ 8 := by norm_num
      exact lt_of_lt_of_le h8
        (pow_le_pow_right₀ (by norm_num) hm)
    have hkey : (4 : ℝ) * (2 : ℝ) ^ L < ((2 : ℝ) ^ m) ^ 2 := by
      have h4m : (8 : ℝ) * (3 : ℝ) ^ m < ((2 : ℝ) ^ m) ^ 2 := by
        have heq : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
          rw [pow_two, ← mul_pow]
          norm_num
        rw [heq]
        have h43' : (8 : ℝ) * (3 : ℝ) ^ m
            < ((4 : ℝ) / 3) ^ m * (3 : ℝ) ^ m :=
          mul_lt_mul_of_pos_right h43 (by positivity)
        have heq2 : ((4 : ℝ) / 3) ^ m * (3 : ℝ) ^ m = (4 : ℝ) ^ m := by
          rw [← mul_pow]
          norm_num
        linarith [h43', heq2.ge]
      have hle2 : (4 : ℝ) * (2 : ℝ) ^ L ≤ 8 * (3 : ℝ) ^ m := by
        linarith [hL2]
      linarith
    have hdiv1 : (1 : ℝ) < ((2 : ℝ) ^ m) ^ 2 / (4 * (2 : ℝ) ^ L) := by
      rw [one_lt_div (by positivity)]
      linarith [hkey]
    have hgt : ((Sub518Evens.stanleyInt489 m).card : ℝ)
        < ((Sub518Evens.stanleyInt489 m).card : ℝ) / ((2 : ℝ) ^ L)
          * ((Sub518Evens.stanleyInt489 m).card : ℝ) ^ 2 / 4 := by
      rw [hcardR]
      have heq : ((2 : ℝ) ^ m) / ((2 : ℝ) ^ L) * ((2 : ℝ) ^ m) ^ 2 / 4
          = ((2 : ℝ) ^ m) * (((2 : ℝ) ^ m) ^ 2 / (4 * (2 : ℝ) ^ L)) := by
        field_simp
      rw [heq]
      exact lt_mul_of_one_lt_right (by positivity) hdiv1
    exact lt_of_le_of_lt (intPairCount_stanley_le498 m) hgt

/-- **Greedy denser-half path ≠ maximum-density interval**
(`greedy_counter498`): for `A = {0,1,2,8,9,10,24,25,26,27,28} ⊆ [0,32)`,
the denser-half chain `[0,32) ⊃ [0,16) ⊃ [0,8)` (left child denser at
both steps: counts 6 vs 5, then 3 vs 3) has densities
`11/32, 6/16, 3/8 ≤ 1/2`, yet the dyadic interval `[24,32)` at the same
scale has density `5/8 > 1/2`. So "stall along the descent path"
implies no ceiling on other dyadic intervals — the hypothesis the
dyadic recursion in the stall branch would need. Counts are `decide`. -/
def greedyCounter498 : Finset ℤ := {0, 1, 2, 8, 9, 10, 24, 25, 26, 27, 28}

theorem greedy_counter498 :
    Sub537Km492.countIn492 greedyCounter498 0 32 = 11 ∧
    Sub537Km492.countIn492 greedyCounter498 0 16 = 6 ∧
    Sub537Km492.countIn492 greedyCounter498 16 16 = 5 ∧
    Sub537Km492.countIn492 greedyCounter498 0 8 = 3 ∧
    Sub537Km492.countIn492 greedyCounter498 8 8 = 3 ∧
    Sub537Km492.countIn492 greedyCounter498 24 8 = 5 ∧
    (11 : ℝ) / 32 ≤ 1 / 2 ∧ (6 : ℝ) / 16 ≤ 1 / 2 ∧ (3 : ℝ) / 8 ≤ 1 / 2 ∧
    (1 / 2 : ℝ) < 5 / 8 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end Erdos787Analytic.Sub566Weighted498

#print axioms Erdos787Analytic.Sub566Weighted498.weightedAt498_iff_avgPair
#print axioms Erdos787Analytic.Sub566Weighted498.density17_498
#print axioms Erdos787Analytic.Sub566Weighted498.midRepInt_le_intPairCount498
#print axioms Erdos787Analytic.Sub566Weighted498.km_loss_le498
#print axioms Erdos787Analytic.Sub566Weighted498.dense_piece498
#print axioms Erdos787Analytic.Sub566Weighted498.uniformInt498_of_dichotomy
#print axioms Erdos787Analytic.Sub566Weighted498.exists_weightedAt498_of_dichotomy498
#print axioms Erdos787Analytic.Sub566Weighted498.stanley_gamma_lb_false498
#print axioms Erdos787Analytic.Sub566Weighted498.greedy_counter498
