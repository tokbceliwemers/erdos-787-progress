import Erdos787Analytic.Sub488Sub201
import Erdos787Analytic.Sub503Transfer
import Erdos787Analytic.Sub518Evens
import Erdos787Analytic.Sub227ProducedScale
import Erdos787Analytic.Sub501Ytransfer

/-!
# Sub498 (scratch): exact `WeightedAt` audit + Sub488 endpoint assembly

Scratch only: `C:\Temp\opencode\sub498_weighteddef.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub498_weighteddef.lean` (retry once).
No `sorry`/`native_decide`. Namespace `Erdos787Analytic.Sub565Weighteddef`.

## Verdicts (proved/cited below; details in the `.md`)

1. **Exact `WeightedAt`** (`Sub366Bridge.WeightedAt`, Sub366Bridge:122-157):
   for every produced-tuple datum at level `kf` (16 fields, §1 below) and
   every `1 ≤ r < kf`, the *single averaged* inequality for
   `S = X''.image f` at `τ₁ = tau1Canon S`, `K = 8·exp(363·kf)`:
   `(2·tau44 τ₁ K (r+1))·#good_r ≤ Σ_{y∈good_r} pairEnergy38 S r y / |extSet38 S r y|`.
   No `(Dd kf)^198`, no `Lam`, no `∀ V ⊆ S`, no `∀ A ⊆ X''` occurs in the
   definition.  Equivalence chain (no hidden hypotheses in the identifications):
   `WeightedFibreBound233 ↔ ∀ kf, WeightedAt kf` (Sub488
   `weightedFibreBound233_iff_weightedAt483`, both directions definitional);
   `WeightedAt kf ↔ ∀ produced tuples, AvgPairWeak231 S τ₁ K`
   (`weightedAt_iff_avgPairWeak498` below; fwd = Sub370 pattern,
   bwd = definitional packaging into `ProducedTuple209`);
   `AvgPairWeak231` is the def at Sub231WeakFibre:127-133.
2. **Averaged, not per-subset.**  The per-subset forms
   `UniformInt252 X'' lam := ∀ A ⊆ X'', |A|² ≤ lam·intPairCount X'' A`
   (Sub252:228-229) and `FibreUniformInt255` (per-fibre, Sub255) are
   *strictly stronger sufficient* routes into `WeightedAt`
   (`weightedAt_of_fibreUniform498` below, citing Sub488/Sub255), not the
   statement itself.  The fat-Cantor/Dens490Avg violators (Sub525) refute
   per-fibre/density-only routes, not `WeightedAt` as stated; nothing in
   `WeightedAt` quantifies over sub-fibres or subsets `V`.
3. **Endpoint assembly with explicit `W`, no other hypotheses.**
   `weighted498_endpoint`: `(∀ kf ≥ W, WeightedAt kf) ⇒
   ∃ N0, ∀ n ≥ N0, B287 n ≤ ↑(g787 n)`, where
   `B287 n = (1/204800)·(log n)^{14/13}·(log log n)^{-22/13}` of Sub401.
   KM is discharged *inside* the proof: Sub488's `g787_lower_bound483`
   (Sub488Sub201:249-254) obtains `⟨C,hC,hKM⟩` from its own
   `km_uncond483` (= Sub412 `exists_KMInput412`, unconditional,
   Sub412KMFinal:33-35) and feeds Sub401 `g787_of_KM_and_weighted287`.
   No remaining named hypothesis.  The literal `KMInput233` of Sub233 is
   false for every `C` (Sub488 `not_kmInput233_483`); the live KM form is
   the restricted `KMInput230le265` (`T.card ≤ M`).
4. **Produced-tuple inventory for a KM proof** (§§3-5, all wrappers):
   threshold/card lower bounds (`thr` form, `log|S| ≥ kf¹³/2048` of Sub227,
   hence the `kf¹³/4096` weakening), `(Dd kf)^198 < |X''|` (Sub501),
   `hk88`/`kf ≥ 2` (`2^88 ≤ kf`), the `N` bounds + `Odd N`, the Sub51
   embedding package (card eq, doubling of `S`, density `17`), Freiman
   order-2 pair iff (no homomorphism, no literal `a+b < N`), and for the
   interval density the *representative* set `reps498 S ⊆ [0,N-1]`
   (`M = N-1`, `M+1 = N`, `dens = α_S ≥ 1/(17·Dd⁴)`, and
   `exp(-800·log kf) ≤ dens` at produced tuples, which needs the sharp
   `log Dd ≤ 181·log kf + 710` intermediate of `log_Mdbl_le_sharp`'s proof
   — the exported Sub252 form `250·log kf + 700` alone only gives
   coefficient `1000`, see §5).  Original `X'' ⊆ ℤ` has no `[0,M]`
   field in `ProducedTuple209`; the interval form is for `reps498 (X''.image f)`.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub565Weighteddef

set_option maxRecDepth 8192

/-! ## §1. Exact statements: `WeightedAt` ≡ `WeightedFibreBound233` ≡ `AvgPairWeak231` -/

/-- **`AvgPairWeak231` quoted** (Sub231WeakFibre:127-133): the single
averaged level inequality for the fixed set `S` itself. -/
theorem avgPairWeak231_spec498 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) :
    Sub231WeakFibre.AvgPairWeak231 (kf := kf) S τ₁ K ↔
      ∀ r : ℕ, 1 ≤ r → r < kf →
        (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
              ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
                / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
  Iff.rfl

/-- **`WeightedAt kf` iff `AvgPairWeak231` at every produced tuple**
(16-field `ProducedTuple209` antecedent; Sub416
`weightedAt_iff_avgPairWeak416`, proof pattern Sub370:109-120 fwd,
definitional packaging bwd).  This `↔` is the whole content of
`WeightedAt`: after the produced fields, the consequent is the single
averaged sum inequality at `S = X''.image f` itself — quantifiers are
over produced tuple data `(X,Y,d,Y0,Xp,N,X'',f,r)`, never over
`V ⊆ S` or `A ⊆ X''`. -/
theorem weightedAt_iff_avgPairWeak498 {kf : ℕ} :
    Sub366Bridge.WeightedAt kf ↔
      ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) := by
  constructor
  · intro hW N _instN X Y Y0 Xp X'' d f hprod r hr1 hrkf
    obtain ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩ := hprod
    exact hW X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
      hthrXp N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  · intro hAvg X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
      hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
    haveI := instN
    have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
        X Y Y0 Xp X'' d f :=
      ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
        hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
    exact hAvg hprod r hr1 hrkf

/-- **`WeightedFibreBound233 ↔ ∀ kf, WeightedAt kf`** (Sub488
`weightedFibreBound233_iff_weightedAt483`, Sub488Sub201:134-147; both
directions are the identity on the 16 produced fields + `r`, no
hypothesis). -/
theorem weightedFibreBound233_iff_weightedAt498 :
    Sub233Assembly.WeightedFibreBound233 ↔
      ∀ kf : ℕ, Sub366Bridge.WeightedAt kf :=
  Sub488Sub201.weightedFibreBound233_iff_weightedAt483

/-- **Full identification**: `WeightedFibreBound233` iff at every `kf`
and every produced tuple, `AvgPairWeak231` at `S = X''.image f`. -/
theorem weightedFibreBound233_iff_avg498 :
    Sub233Assembly.WeightedFibreBound233 ↔
      ∀ kf : ℕ, ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
        {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) := by
  rw [weightedFibreBound233_iff_weightedAt498]
  exact forall_congr' fun kf => weightedAt_iff_avgPairWeak498

/-- **`UniformInt252` quoted** (Sub252MainTerm:228-229) — *for contrast*:
this is the per-subset form `∀ A ⊆ X''`, which does **not** occur in
`WeightedAt`/`AvgPairWeak231`. -/
theorem uniformInt252_spec498 (X'' : Finset ℤ) (lam : ℝ) :
    Sub252MainTerm.UniformInt252 X'' lam ↔
      ∀ A ⊆ X'', (A.card : ℝ) ^ 2 ≤ lam * Sub252MainTerm.intPairCount X'' A :=
  Iff.rfl

/-- **Per-fibre ⇒ averaged (strictly stronger sufficient route)**:
`FibreUniformInt255` at every produced tuple ⇒ `WeightedAt kf`
(Sub488 `weightedAt_of_fibreUniform483`, Sub488Sub201:156-168, via
Sub255 `countingInput_of_produced_fibreUniform` termwise).  The converse
is not asserted anywhere: `WeightedAt` needs only the averaged sum. -/
theorem weightedAt_of_fibreUniform498 {kf : ℕ}
    (hu : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp Xpp d f →
        Sub255FibreUniform.FibreUniformInt255 Xpp f
          (8 * Real.exp (363 * (kf : ℝ)))) :
    Sub366Bridge.WeightedAt kf :=
  Sub488Sub201.weightedAt_of_fibreUniform483 hu

/-! ## §2. KM unconditional + endpoint assembly (`weighted498_endpoint`) -/

/-- **Unconditional KM, restricted form** (Sub412
`exists_KMInput412`, Sub412KMFinal:33-35): `∃ C, 0 < C ∧
KMInput230le265 C`.  No hypotheses. -/
theorem km_uncond498 :
    ∃ C : ℝ, 0 < C ∧ Sub302KmAssembly.KMInput230le265 C :=
  Sub412KMFinal.exists_KMInput412

/-- Sub488's own KM discharge (`km_uncond483`, Sub488Sub201:121-123) is
the same term: its proof is `Sub412KMFinal.exists_KMInput412`. -/
theorem km_uncond_via488498 :
    ∃ C : ℝ, 0 < C ∧ Sub302KmAssembly.KMInput230le265 C :=
  Sub488Sub201.km_uncond483

/-- **Assembly (explicit `W`)**: `(∀ kf ≥ W, WeightedAt kf) ⇒`
exact Sub488 `g787_lower_bound483` conclusion (`B287` form, Sub401).
Proof route inside the cited theorems: Sub412 KM (above) → Sub401
`g787_of_KM_and_weighted287` (Sub401Endpoint:376-382) → Sub366
`eventual_count`/`host_bound_intAtScale`.  No other hypothesis remains
(Sub488Sub201:249-254 is the same two lines). -/
theorem weighted498_endpoint {W : ℕ}
    (hW : ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) :=
  Sub401Endpoint.g787_of_KM_and_weighted287 km_uncond498 ⟨W, hW⟩

/-- **Explicit-bound form**: same conclusion with `B287` unfolded
(`B287_eq287` is `rfl`, Sub401Endpoint:89-93):
`(1/204800)·(log n)^{14/13}·(log log n)^{-22/13} ≤ ↑(g787 n)` —
the Sub201/Sub366 shape verbatim. -/
theorem weighted498_endpoint_explicit {W : ℕ}
    (hW : ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := weighted498_endpoint hW
  refine ⟨N0, fun n hn => ?_⟩
  have h := hN0 n hn
  rwa [Sub401Endpoint.B287_eq287] at h

/-- **Arbitrary integer hosts form** (Sub488 `forall_int_host_bound483`,
Sub488Sub201:229-235, fed with Sub412 KM): `B287 n ≤ ↑(hostMaxOfHost200 A)`
for every `A : Finset ℤ` of card `n`. -/
theorem weighted498_endpoint_int {W : ℕ}
    (hW : ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ A : Finset ℤ, A.card = n →
      Sub401Endpoint.B287 n
        ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) :=
  Sub488Sub201.forall_int_host_bound483 ⟨W, hW⟩

/-- **Arbitrary real hosts form** (Sub488 `forall_real_host_bound483`,
Sub488Sub201:239-244): `B287 n ≤ ↑(hostMaxReal A)` for every
`A : Finset ℝ` of card `n` (Sub205 `hostMaxReal`). -/
theorem weighted498_endpoint_real {W : ℕ}
    (hW : ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ A : Finset ℝ, A.card = n →
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.hostMaxReal A : ℕ) : ℝ) :=
  Sub488Sub201.forall_real_host_bound483 ⟨W, hW⟩

/-- **`g787_lower_bound483` restated with explicit `W`** (Sub488Sub201:249-254
verbatim conclusion; proof there obtains KM from Sub412, see
`km_uncond_via488498`). -/
theorem g787_lower_bound483_explicitW498 {W : ℕ}
    (hW : ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) :=
  Sub488Sub201.g787_lower_bound483 ⟨W, hW⟩

/-! ## §3. Produced-tuple fact inventory for a KM proof (cardinality/scale) -/

/-- Produced chain (Sub518 `produced_chain489`, Sub518Evens:89-100):
`X'' ⊆ Xp ⊆ X`, diagonal avoidance on `Xp`, `hno` on `X`, `1 ≤ kf`. -/
theorem produced_chain498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    X'' ⊆ Xp ∧ Xp ⊆ X ∧ (∀ a ∈ Xp, a + a ∉ Y) ∧
      (∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) ∧
      1 ≤ kf :=
  Sub518Evens.produced_chain489 hprod

/-- `2 ≤ kf` at a produced tuple (via `ThresholdData.hkbig` →
`hk88_of_threshold215`, Sub215FourierPair:1032-1034). -/
theorem produced_kf_two498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    2 ≤ kf :=
  (Sub215FourierPair.hk88_of_threshold215 hprod.1).2

/-- `(2:ℝ)^88 ≤ kf` at a produced tuple (same source). -/
theorem produced_hk88_498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (2 : ℝ) ^ 88 ≤ (kf : ℝ) :=
  (Sub215FourierPair.hk88_of_threshold215 hprod.1).1

/-- `|S| = |X''|` for `S = X''.image f` (Freiman injectivity on `X''`;
Sub13Freiman `card_image_eq_card_of_freimanIso`, field `hf`). -/
theorem produced_cardS498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (X''.image f).card = X''.card :=
  Sub13Freiman.card_image_eq_card_of_freimanIso
    hprod.2.2.2.2.2.2.2.2.2.2.2.1 (Set.Subset.refl _)

/-- **Threshold cardinality form (exact)**: `thr ≤ 691200·C1²·kf²⁹·(2·|X''|)`
from the `hthrXp` field (`ProducedTuple209:608-610`) + halving
(`|Xp| ≤ 2|X''|`, field `:612`), where
`thr = oneThirteenthThreshold (1/1024) kf`, `C1² = ((2)^36·(3/2)^13)²`. -/
theorem produced_thr_le498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
        * (2 * (X''.card : ℝ)) := by
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, _hXpne,
    hthrXp, _hXsub, hhalf, _hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  have hXp_le : (Xp.card : ℝ) ≤ 2 * (X''.card : ℝ) := by linarith [hhalf]
  refine le_trans hthrXp ?_
  have hcoeff : (0 : ℝ)
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29 := by
    positivity
  exact mul_le_mul_of_nonneg_left hXp_le hcoeff

/-- **Log threshold floor**: `kf¹³/1024 ≤ log (thr)` at any `1 ≤ kf`
(`thr = exp((1/1024)·kf¹³·(log(2kf)+1)⁹)`, OneThirteenthScale:40-41;
`(log(2kf)+1)⁹ ≥ 1`). -/
theorem log_thr_ge498 {kf : ℕ} (hk1 : 1 ≤ kf) :
    (kf : ℝ) ^ 13 / 1024
      ≤ Real.log (oneThirteenthThreshold (1 / 1024) kf) := by
  have hkfR : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk1
  have hlognn : (0 : ℝ) ≤ Real.log (2 * (kf : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hpow1 : (1 : ℝ) ≤ (Real.log (2 * (kf : ℝ)) + 1) ^ 9 :=
    one_le_pow₀ (by linarith)
  unfold oneThirteenthThreshold
  rw [Real.log_exp]
  calc (kf : ℝ) ^ 13 / 1024 = (1 / 1024) * (kf : ℝ) ^ 13 * 1 := by ring
    _ ≤ (1 / 1024) * (kf : ℝ) ^ 13 * (Real.log (2 * (kf : ℝ)) + 1) ^ 9 :=
        mul_le_mul_of_nonneg_left hpow1 (by positivity)

/-- **Produced scale, `2048` form** (Sub227 `log_card_ge_produced227`,
Sub227ProducedScale:249-252): `kf¹³/2048 ≤ log|S|`. -/
theorem produced_log_cardS_2048_498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (kf : ℝ) ^ 13 / 2048 ≤ Real.log ((X''.image f).card : ℝ) :=
  Sub227ProducedScale.log_card_ge_produced227 hprod

/-- **Produced scale, `4096` form for `|X''|`** (weakening of the `2048`
form above + `|S| = |X''|`): `kf¹³/4096 ≤ log|X''|`.  The in-tree sharp
constant is `2048` (Sub227); `4096` is a corollary, not a separate lemma. -/
theorem produced_log_cardXpp_4096_498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (kf : ℝ) ^ 13 / 4096 ≤ Real.log (X''.card : ℝ) := by
  have h2048 := produced_log_cardS_2048_498 hprod
  have hcard : ((X''.image f).card : ℝ) = (X''.card : ℝ) := by
    exact_mod_cast produced_cardS498 hprod
  rw [hcard] at h2048
  have hle : (kf : ℝ) ^ 13 / 4096 ≤ (kf : ℝ) ^ 13 / 2048 :=
    div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) 13)
      (by norm_num) (by norm_num)
  linarith [hle, h2048]

/-- **Budget vs card** (Sub501 `budget_lt_cardX''485`, Sub501Ytransfer:531-535):
`((Dd kf)·kf)^198 < |X''|` at every produced tuple (from `hthrXp` +
halving; the `(Dd kf)^198` *loss* is far below `|X''|`). -/
theorem produced_budget198_lt_card498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((Sub69MdblBound.Dd kf) * (kf : ℝ)) ^ 198 < (X''.card : ℝ) :=
  Sub501Ytransfer.budget_lt_cardX''485 hprod

/-- Corollary: `(Dd kf)^198 < |X''|` (since `Dd kf ≤ (Dd kf)·kf`). -/
theorem produced_Dd198_lt_card498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (Sub69MdblBound.Dd kf) ^ 198 < (X''.card : ℝ) := by
  have hk1 : 1 ≤ kf := hprod.1.1
  have hkfR : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk1
  have hDdnn : (0 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.Dd_nonneg kf
  have hle : Sub69MdblBound.Dd kf ≤ Sub69MdblBound.Dd kf * (kf : ℝ) := by
    calc Sub69MdblBound.Dd kf = Sub69MdblBound.Dd kf * 1 := by ring
      _ ≤ Sub69MdblBound.Dd kf * (kf : ℝ) :=
          mul_le_mul_of_nonneg_left hkfR hDdnn
  exact lt_of_le_of_lt (pow_le_pow_left₀ hDdnn hle 198)
    (produced_budget198_lt_card498 hprod)

/-- **`N` fields at a produced tuple** (`ProducedTuple209:614-617`):
`4·|2•Xp-2•Xp| < N ≤ 8·|2•Xp-2•Xp|+1`, real Plünnecke form, `Odd N`.
Note: the `< N` control is on the *difference-set card* `4·|2Xp-2Xp|`,
giving Freiman-embedding room; there is no literal `a+b < N` field. -/
theorem produced_N_bounds498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    4 * (2 • Xp - 2 • Xp).card < N ∧ N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 ∧
      ((N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1) ∧ Odd N := by
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, _hXpne,
    _hthrXp, _hXsub, _hhalf, _hf, hNgt, hNle, hNbound, hNodd⟩ := hprod
  exact ⟨hNgt, hNle, hNbound, hNodd⟩

/-- **Sub51 embedding package at a produced tuple**
(Sub51EmbeddingPackage.`embedding_package_of_Nle_real`, TuranConflict:16046-16066,
at `D = Dd kf`): `0 < |S|`, `S` nonempty, `|S| = |X''|`, doubling of `S`
at `2·Dd kf`, density `17` (component 7). -/
theorem produced_embedding_package498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    0 < (X''.image f).card ∧ (X''.image f).Nonempty ∧
      (X''.image f).card = X''.card ∧ 0 < X''.card ∧
      ((((X''.image f) + (X''.image f)).card : ℝ)
        ≤ (2 * Sub69MdblBound.Dd kf) * ((X''.image f).card : ℝ)) ∧
      (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
        ≤ ((X''.image f).card : ℝ) := by
  have hk1 : 1 ≤ kf := hprod.1.1
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, hdouble, _hXpdiag, hXpne,
    _hthrXp, hXsub, hhalf, hf, _hNgt, _hNle, hNbound, hNodd⟩ := hprod
  obtain ⟨_hNodd, hSpos, hSne, hScard, hXpos, hdoubleS, hdens, _⟩ :=
    Sub51EmbeddingPackage.embedding_package_of_Nle_real hXpne
      (Sub69MdblBound.one_le_Dd hk1) hdouble hNodd hNbound hXsub hhalf hf
  exact ⟨hSpos, hSne, hScard, hXpos, hdoubleS, hdens⟩

/-- **Freiman order-2 pair iff at a produced tuple** (Sub503
`freiman_pair_iff486`, Sub503Transfer:200-203): for `a,b,c,d ∈ X''`,
`f a + f b = f c + f d ↔ a + b = c + d` in `ZMod N`/`ℤ`.  `f` is not a
homomorphism and no `a+b < N` is asserted; pair counts transfer by this
iff (Sub503 `pair_and_card_transfer486`). -/
theorem produced_freiman_pair_iff498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {a b c d : ℤ} (ha : a ∈ X'') (hb : b ∈ X'') (hc : c ∈ X'') (hd : d ∈ X'') :
    f a + f b = f c + f d ↔ a + b = c + d :=
  Sub503Transfer.freiman_pair_iff486
    hprod.2.2.2.2.2.2.2.2.2.2.2.1 ha hb hc hd

/-! ## §4. Interval representatives, density (`γz`), `M ≤ N` -/

/-- **Integer representatives** of `S ⊆ ZMod N` in `[0,N)`:
`reps498 S = S.image (fun z => (z.val : ℤ))`.  This is the set to which
an interval-form KM hypothesis (`T ⊆ [0,M]`, `dens = |T|/(M+1)`)
applies; original `X'' ⊆ ℤ` carries no `[0,M]` field. -/
noncomputable def reps498 {N : ℕ} (S : Finset (ZMod N)) : Finset ℤ :=
  S.image (fun z => ((z.val : ℤ)))

/-- Interval density with denominator `M+1`: `dens498 T M = |T|/(M+1)`. -/
noncomputable def dens498 (T : Finset ℤ) (M : ℕ) : ℝ :=
  (T.card : ℝ) / ((M : ℝ) + 1)

/-- `|reps498 S| = |S|` (Sub233 `card_reps233`, Sub233Assembly:163-165). -/
theorem reps498_card498 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (reps498 S).card = S.card :=
  Sub233Assembly.card_reps233 S

/-- `reps498 S ⊆ [0,N]` (Sub233 `reps_subset_Icc233`, :167-175). -/
theorem reps498_subset_closed498 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    reps498 S ⊆ Finset.Icc (0 : ℤ) (N : ℤ) :=
  Sub233Assembly.reps_subset_Icc233 S

/-- `reps498 S ⊆ [0, N-1]` (sharper: `z.val < N`): with `M = N-1`,
`M + 1 = N` when `1 ≤ N`, so `dens498 (reps498 S) (N-1) = |S|/N = α_S`. -/
theorem reps498_subset_pred498 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    reps498 S ⊆ Finset.Icc (0 : ℤ) (((N - 1 : ℕ)) : ℤ) := by
  intro x hx
  obtain ⟨z, _hz, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_Icc]
  have hlt : z.val < N := ZMod.val_lt z
  have hle : z.val ≤ N - 1 := by omega
  refine ⟨Int.natCast_nonneg _, ?_⟩
  exact_mod_cast hle

/-- Midpoint triples of representatives inject into modular ones
(Sub233 `midRepInt233_reps_le_midRepSum44`, :180-182): the `M = N`
KM application form (`|reps| = |S| ≤ N`). -/
theorem reps498_midRep_le498 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    Sub233Assembly.midRepInt233 (reps498 S)
      ≤ Sub44Propagation.midRepSum44 S :=
  Sub233Assembly.midRepInt233_reps_le_midRepSum44 S

/-- `dens498 (reps498 S) (N-1) = α_S = |S|/N` for `1 ≤ N`
(denominator `((N-1:ℕ):ℝ)+1 = (N:ℝ)`). -/
theorem dens498_reps_pred498 {N : ℕ} [NeZero N] (hN : 1 ≤ N) (S : Finset (ZMod N)) :
    dens498 (reps498 S) (N - 1) = (S.card : ℝ) / (N : ℝ) := by
  unfold dens498
  rw [reps498_card498]
  congr 1
  rw [Nat.cast_sub hN, Nat.cast_one]
  ring

/-- At a produced tuple: `dens498 (reps498 S) (N-1) = alpha250 S`
(Sub250 `alpha250`, Sub250GapFibre:257-258), `M = N-1 ≤ N`, `M+1 = N`.
`Odd N` (field) gives `1 ≤ N`. -/
theorem produced_dens_eq_alpha498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    dens498 (reps498 (X''.image f)) (N - 1)
      = Sub250GapFibre.alpha250 (X''.image f) := by
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hN1 : 1 ≤ N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  unfold Sub250GapFibre.alpha250
  exact dens498_reps_pred498 hN1 _

/-- **Density floor `17` at a produced tuple, interval form**
(Sub503 `density17_of_produced486`, Sub503Transfer:381-387):
`1/(17·(Dd kf)^4) ≤ dens498 (reps498 S) (N-1)`, i.e. `α_S` floor with
`M+1 = N ≤ N` (ambient `ZMod N` density). -/
theorem produced_dens_ge_floor498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ dens498 (reps498 (X''.image f)) (N - 1) := by
  rw [produced_dens_eq_alpha498 hprod]
  exact (Sub503Transfer.density17_of_produced486 hprod).2

/-! ## §5. `Dd` log bounds and the `exp(-800·log kf)` density form -/

/-- **`log (Dd kf) ≤ 250·log kf + 700`** (Sub252 `log_Dd_le252`,
Sub252MainTerm:303-313; via `Dd ≤ Mdbl` + `log_Mdbl_le_166`). -/
theorem log_Dd_le498 {kf : ℕ} (hk2 : 2 ≤ kf) :
    Real.log (Sub69MdblBound.Dd kf) ≤ 250 * Real.log (kf : ℝ) + 700 :=
  Sub252MainTerm.log_Dd_le252 hk2

/-- **`log ((Dd kf)^198) ≤ 198·(250·log kf + 700)`** (the `Lam_W = (Dd kf)^198`
log-budget form, from `log_Dd_le498`). -/
theorem log_Dd_pow198_le498 {kf : ℕ} (hk2 : 2 ≤ kf) :
    Real.log ((Sub69MdblBound.Dd kf) ^ 198)
      ≤ 198 * (250 * Real.log (kf : ℝ) + 700) := by
  rw [Real.log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left (log_Dd_le498 hk2) (by norm_num)

/-- **`(Dd kf)^198 ≤ exp(363·kf)` for `kf ≥ 10^12`** (Sub514
`Dd198_le_exp363_488`, Sub514Freiman:600-601). -/
theorem Dd198_le_exp363498 {kf : ℕ} (hkf : 10 ^ 12 ≤ kf) :
    (Sub69MdblBound.Dd kf) ^ 198 ≤ Real.exp (363 * (kf : ℝ)) :=
  Sub514Freiman.Dd198_le_exp363_488 hkf

/-- **Sharp intermediate `log (Dd kf) ≤ 181·log kf + 710`** (`2 ≤ kf`).
This is the unexported middle step of TuranConflict
`log_Mdbl_le_sharp` (TuranConflict:33048-33049: `31 + 6·(111 + 28·log k)
+ 13·(1 + log k) = 710 + 181·log k`, weakened there to `700 + 250·log k`);
cf. Sub505Basis:517-525, which records that no exported `181`-coefficient
lemma exists in-tree and takes it as a hypothesis.  Proof below follows
that route verbatim from exported pieces (`C2_le`, `log_C1_le_49`,
`log_two_le_one`) with `Dd` in place of `Mdbl` (one fewer `log 2`). -/
theorem log_Dd_le181_498 {k : ℕ} (hk : 2 ≤ k) :
    Real.log (Sub69MdblBound.Dd k) ≤ 181 * Real.log (k : ℝ) + 710 := by
  have hk1 : 1 ≤ k := by omega
  have hK2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hKpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hC1pos : (0 : ℝ) < Sub69MdblBound.C1 :=
    lt_of_lt_of_le zero_lt_one Sub69MdblBound.C1_ge_one
  have hC2pos : (0 : ℝ) < (Sub69MdblBound.C2 k : ℝ) :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_C2_real hk1)
  have hlog230400 : Real.log (230400 : ℝ) ≤ 13 := by
    have h := Real.log_le_log (show (0 : ℝ) < 230400 by norm_num)
      (show (230400 : ℝ) ≤ (2 : ℝ) ^ 18 by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9]
  have hC2le230400 : (Sub69MdblBound.C2 k : ℝ)
      ≤ 230400 * Sub69MdblBound.C1 ^ 2 * (k : ℝ) ^ 28 := by
    refine le_trans (Sub69MdblBound.C2_le hk1) ?_
    have heq : (2 : ℝ) * 115200 * Sub69MdblBound.C1 ^ 2 * (k : ℝ) ^ 28
        = 230400 * Sub69MdblBound.C1 ^ 2 * (k : ℝ) ^ 28 := by ring
    exact le_of_eq heq
  have hlogC2_le : Real.log (Sub69MdblBound.C2 k : ℝ)
      ≤ 111 + 28 * Real.log (k : ℝ) := by
    have hle := Real.log_le_log hC2pos hC2le230400
    have heq : Real.log (230400 * Sub69MdblBound.C1 ^ 2 * (k : ℝ) ^ 28)
        = Real.log 230400 + 2 * Real.log Sub69MdblBound.C1
          + 28 * Real.log (k : ℝ) := by
      rw [Real.log_mul
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hC1pos.ne'))
          (pow_ne_zero 28 hKpos.ne'),
        Real.log_mul (by norm_num) (pow_ne_zero 2 hC1pos.ne'),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [heq] at hle
    linarith [hlog230400, Sub69MdblBound.log_C1_le_49]
  have hlog3K2 : Real.log (3 * (k : ℝ) / 2) ≤ 1 + Real.log (k : ℝ) := by
    have h32 : Real.log ((3 : ℝ) / 2) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith
    have heqarg : 3 * (k : ℝ) / 2 = ((3 : ℝ) / 2) * (k : ℝ) := by ring
    rw [heqarg, Real.log_mul (by norm_num) hKpos.ne']
    linarith
  have h3K2pos : (0 : ℝ) < 3 * (k : ℝ) / 2 := by linarith
  have hDd_eq : Real.log (Sub69MdblBound.Dd k)
      = 30 * Real.log 2 + 6 * Real.log (Sub69MdblBound.C2 k : ℝ)
        + 13 * Real.log (3 * (k : ℝ) / 2) := by
    have hC2ne : (Sub69MdblBound.C2 k : ℝ) ≠ 0 := hC2pos.ne'
    unfold Sub69MdblBound.Dd
    rw [Real.log_mul
        (mul_ne_zero (pow_ne_zero 30 (by norm_num : (2 : ℝ) ≠ 0))
          (pow_ne_zero 6 hC2ne))
        (pow_ne_zero 13 h3K2pos.ne'),
      Real.log_mul (pow_ne_zero 30 (by norm_num : (2 : ℝ) ≠ 0))
        (pow_ne_zero 6 hC2ne),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hDd_eq]
  have hlog2 : Real.log 2 ≤ 1 := Sub69MdblBound.log_two_le_one
  linarith [hlog2, hlogC2_le, hlog3K2]

/-- Helper: `exp(-a) ≤ 1/(17·Dd⁴)` whenever `log 17 + 4·log Dd ≤ a`. -/
theorem exp_neg_le_floor498 {kf : ℕ} (hk1 : 1 ≤ kf) {a : ℝ}
    (ha : Real.log 17 + 4 * Real.log (Sub69MdblBound.Dd kf) ≤ a) :
    Real.exp (-a)
      ≤ 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) := by
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd hk1)
  have heq : (1 : ℝ) / (17 * (Sub69MdblBound.Dd kf) ^ 4)
      = Real.exp (-(Real.log 17 + 4 * Real.log (Sub69MdblBound.Dd kf))) := by
    have e1 : Real.exp (Real.log (17 : ℝ)) = 17 := Real.exp_log (by norm_num)
    have e2 : Real.exp (4 * Real.log (Sub69MdblBound.Dd kf))
        = (Sub69MdblBound.Dd kf) ^ 4 := by
      have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, Real.exp_nat_mul, Real.exp_log hDdpos]
    rw [one_div, Real.exp_neg, Real.exp_add, e1, e2]
  rw [heq]
  exact Real.exp_le_exp.mpr (neg_le_neg ha)

/-- **`exp(-800·log kf) ≤ dens498 (reps498 S) (N-1)` at a produced tuple**
(`hk88` gives `log kf ≥ 60`; sharp `181` bound gives
`log 17 + 4·log Dd ≤ 724·log kf + 2856 ≤ 800·log kf`).
**Caveat:** the exported Sub252 bound (`250·log kf + 700`) alone yields
only coefficient `1000` (`exp(-1100·log kf)` at this scale); the `800`
form requires `log_Dd_le181_498` above. -/
theorem produced_dens_ge_exp800_498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    Real.exp (-(800 * Real.log (kf : ℝ)))
      ≤ dens498 (reps498 (X''.image f)) (N - 1) := by
  have hk1 : 1 ≤ kf := hprod.1.1
  have hk2 : 2 ≤ kf := produced_kf_two498 hprod
  have hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ) := produced_hk88_498 hprod
  have hL60 : (60 : ℝ) ≤ Real.log (kf : ℝ) := by
    have h := Real.log_le_log (show (0 : ℝ) < (2 : ℝ) ^ 88 by positivity) hk88
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  have hlog17 : Real.log (17 : ℝ) ≤ 16 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 17 by norm_num)
    linarith
  have hbound : Real.log 17 + 4 * Real.log (Sub69MdblBound.Dd kf)
      ≤ 800 * Real.log (kf : ℝ) := by
    have h181 := log_Dd_le181_498 hk2
    linarith [h181, hlog17, hL60]
  exact le_trans (exp_neg_le_floor498 hk1 hbound)
    (produced_dens_ge_floor498 hprod)

/-- **Representative-set package at a produced tuple** (the §4 facts in
one statement, for direct KM consumption with `M = N-1`):
`reps ⊆ [0,N-1]`, `|reps| = |X''|`, `dens498 reps (N-1) = α_S`,
floor `1/(17·Dd⁴) ≤ dens`, `exp(-800·log kf) ≤ dens`, `Odd N`, `M+1 = N`. -/
theorem produced_reps_package498 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    reps498 (X''.image f) ⊆ Finset.Icc (0 : ℤ) (((N - 1 : ℕ)) : ℤ) ∧
      (reps498 (X''.image f)).card = X''.card ∧
      dens498 (reps498 (X''.image f)) (N - 1)
        = Sub250GapFibre.alpha250 (X''.image f) ∧
      1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)
        ≤ dens498 (reps498 (X''.image f)) (N - 1) ∧
      Real.exp (-(800 * Real.log (kf : ℝ)))
        ≤ dens498 (reps498 (X''.image f)) (N - 1) ∧
      Odd N ∧ (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hN1 : 1 ≤ N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  refine ⟨reps498_subset_pred498 _, ?_, produced_dens_eq_alpha498 hprod,
    produced_dens_ge_floor498 hprod, produced_dens_ge_exp800_498 hprod,
    hNodd, ?_⟩
  · rw [reps498_card498, produced_cardS498 hprod]
  · rw [Nat.cast_sub hN1, Nat.cast_one]
    ring

end Erdos787Analytic.Sub565Weighteddef

#print axioms Erdos787Analytic.Sub565Weighteddef.avgPairWeak231_spec498
#print axioms Erdos787Analytic.Sub565Weighteddef.weightedAt_iff_avgPairWeak498
#print axioms Erdos787Analytic.Sub565Weighteddef.weightedFibreBound233_iff_weightedAt498
#print axioms Erdos787Analytic.Sub565Weighteddef.weightedFibreBound233_iff_avg498
#print axioms Erdos787Analytic.Sub565Weighteddef.uniformInt252_spec498
#print axioms Erdos787Analytic.Sub565Weighteddef.weightedAt_of_fibreUniform498
#print axioms Erdos787Analytic.Sub565Weighteddef.km_uncond498
#print axioms Erdos787Analytic.Sub565Weighteddef.weighted498_endpoint
#print axioms Erdos787Analytic.Sub565Weighteddef.weighted498_endpoint_explicit
#print axioms Erdos787Analytic.Sub565Weighteddef.weighted498_endpoint_int
#print axioms Erdos787Analytic.Sub565Weighteddef.weighted498_endpoint_real
#print axioms Erdos787Analytic.Sub565Weighteddef.g787_lower_bound483_explicitW498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_chain498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_thr_le498
#print axioms Erdos787Analytic.Sub565Weighteddef.log_thr_ge498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_log_cardS_2048_498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_log_cardXpp_4096_498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_budget198_lt_card498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_Dd198_lt_card498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_N_bounds498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_embedding_package498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_freiman_pair_iff498
#print axioms Erdos787Analytic.Sub565Weighteddef.reps498_card498
#print axioms Erdos787Analytic.Sub565Weighteddef.reps498_subset_pred498
#print axioms Erdos787Analytic.Sub565Weighteddef.reps498_midRep_le498
#print axioms Erdos787Analytic.Sub565Weighteddef.dens498_reps_pred498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_dens_eq_alpha498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_dens_ge_floor498
#print axioms Erdos787Analytic.Sub565Weighteddef.log_Dd_le498
#print axioms Erdos787Analytic.Sub565Weighteddef.log_Dd_pow198_le498
#print axioms Erdos787Analytic.Sub565Weighteddef.Dd198_le_exp363498
#print axioms Erdos787Analytic.Sub565Weighteddef.log_Dd_le181_498
#print axioms Erdos787Analytic.Sub565Weighteddef.exp_neg_le_floor498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_dens_ge_exp800_498
#print axioms Erdos787Analytic.Sub565Weighteddef.produced_reps_package498
