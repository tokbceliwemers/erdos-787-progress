import Erdos787Analytic.Sub366Bridge
import Erdos787Analytic.Sub263SignedMain
import Erdos787Analytic.Sub261GapFibreFix

/-!
# Sub279 (scratch): `WeightedAt` from `SignedMainInput257`; the KM attempt
and its exact conversion loss

Scratch only: `C:\Temp\opencode\sub279_weightedat.lean`. No edits to
`proofs/`, `verify_all.py`, `README`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub279_weightedat.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## What is proved here

* §1 (`weightedAt_of_signedMain279`): **`SignedMainInput257` at produced
  tuples ⇒ `WeightedAt kf`, for every `kf` (no threshold).** The
  hypothesis is exactly Sub263's `hInput` shape
  (`avgPairWeak231_of_signedMainInput257_at_produced`): at every produced
  tuple, for every `D` with Chang tail `‖Ŝ‖ ≤ α/2` outside `closure(D)`
  and `TailGain217` at that `D`, `SignedMainInput257` at `D`. The
  identification with `WeightedAt` (Sub366Bridge:122-157) is verbatim:
  after the produced-tuple antecedents, `WeightedAt` asks for
  `∀ r, 1 ≤ r → r < kf → (2τ(r+1))·#good_r ≤ Σ_{good_r} pair/|E_y|`
  at `S = X''.image f`, `τ₁ = tau1Canon S`, `K = 8·exp(363·kf)` — exactly
  `AvgPairWeak231` (Sub231:127-133) at those parameters, and exactly the
  conclusion of Sub263 at the produced tuple. Also the converse
  identification (`avgPairWeak231_of_weightedAt279`), the existential-`D`
  sharpening (`weightedAt_of_signedMainExists279`: only one admissible
  `D` per produced tuple is needed — internally Sub263 uses only the
  single `D219` from Sub219 `tailGain217_at_produced219`), the
  Sub261 per-level route (`weightedAt_of_perLevel279`), and the eventual
  wrapper (`weightedAt_eventual279`): `∃ W, (SignedMain at produced) →
  ∀ kf ≥ W, WeightedAt kf` with `W = 0` (no threshold is needed once
  `SignedMainInput257` is assumed at produced tuples).
* §2 (the KM attempt, honestly): the **absolute (triangle) bound** for the
  averaged signed main term. With `Φ = (mainSet215 D)∖{0}`,
  `B_ψ = specB215`:
  `‖errSumPart_Φ‖ ≤ N²·Σ_{ψ∈Φ}‖Ŝ(ψ+ψ)‖·B_ψ` (`norm_errSumPart_le279`,
  swap of the `y`- and `ψ`-sums, Sub215 `norm_errPart215_le`), hence the
  crude bound `‖errSumPart_Φ‖ ≤ |S|^{r+3}/τ(r)`
  (`norm_errSumPart_main_le279`, via Sub219 `specB219_le_A219_div219`,
  `A219_le_crude219` `A_r(ψ) ≤ |S|^{r+2}/N²`, and
  `Σ_{ψ∈Φ}‖Ŝ(2ψ)‖ ≤ |S|` by doubling injectivity + `‖Ŝ‖ ≤ α`).
  **Conversion loss**: at produced tuples this crude bound exceeds the
  `SignedMainInput257` allowance `(1/4)ατ(r)#good_r` by a factor
  `≥ 4|S|` (`allowance_mul_card_le_absBound279`), and by
  `≥ 4·exp(kf¹³/2048)` using Sub227 `log|S| ≥ kf¹³/2048`
  (`absBound_exceeds_allowance_exp279`). So the triangle route does not
  close at any large `kf` — the `log|S|` slack goes the *wrong way*
  (larger `|S|` ⇒ relatively worse absolute bound), contrary to the
  heuristic that the univ→good loss is absorbable at large `kf`. The
  heuristic's `|μ̂|^{2r+2}`/`α^r` decay is also not available:
  `A_r(ψ) = Σ_{univ^r}|Ê_y(ψ)|²` has no such decay inside `M_D`
  (Sub219's `(r+1)η²` gain is for `2ψ ∉ closure(D)`, i.e. the tail;
  cf. Sub271 §3).
* §3: the sharp absolute hypothesis that *would* close
  (`AbsMainBound279`: `N²Σ_{ψ∈M_D∖0}‖Ŝ(2ψ)‖B_ψ ≤ (1/4)ατ(r)#good_r`)
  implies `SignedMainInput257`
  (`signedMainInput257_of_absMainBound279`). This isolates exactly what
  KM would have to supply — an *upper* bound on a weighted spectral sum.
* §4: what KM actually supplies at produced tuples is only level 0:
  `KMInput230le265 C` + budget ⇒ hp1
  (`|S|²/(8exp(363kf)) ≤ midRepSum44 S`, Sub366 `hp1_restricted`) ⇒
  `Re(err215 S S) ≥ -α|S|²` (Sub263 `re_err215_self_ge_of_hp1_257`):
  one fibre, all characters, `r = 0`, with the main term essentially
  cancelled (`km_level0_only279`). And the fourth moment has the
  KM-independent upper bound `Σ_ψ‖Ŝψ‖⁴ ≤ α³`
  (`sum_norm_pow_four_le279`, Parseval + `‖Ŝ‖ ≤ α`): KM lower-bounds
  midpoint triples/energy, so it cannot improve any *upper* bound on
  `max|Ŝ|` or on `Σ_{M_D}|Ŝ|` beyond this trivial one. Hence
  `max|Ŝ|² ≤ (Σ|Ŝ|⁴)^{1/2}` is useless in the needed direction.

## What is NOT proved

`∃ W, KMInput230le265 C → ∀ kf ≥ W, WeightedAt kf` from KM alone. By
§2–§4, the absolute/triangle route loses `≥ 4|S| ≥ 4exp(kf¹³/2048)`,
growing with `kf`; KM's in-tree content at produced tuples is exactly
the level-0 hp1 bound. `SignedMainInput257` at `D219`
(equivalently `TripleTau218(D219)`, Sub264) remains the exact remaining
input, as does the Sub261 `UniformInt` per-level input
(`weightedAt_of_perLevel279` shows it also suffices, with loss
`lam ≤ K = 8exp(363kf)`). Discharging `KMInput230le265` itself is the
KmInputs277 workstream; KM alone does not give (2).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open Erdos787Analytic.Sub219ModelSq
open Erdos787Analytic.Sub231WeakFibre
open Erdos787Analytic.Sub263SignedMain
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub366Bridge
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub370WeightedAt

set_option maxRecDepth 8192

/-! ## §1. Identification: `WeightedAt` at a produced tuple is `AvgPairWeak231` -/

/-- **Converse identification**: `WeightedAt kf` at a produced tuple is
`AvgPairWeak231` at `S = X''.image f`, `τ₁ = tau1Canon S`,
`K = 8·exp(363·kf)`. Verbatim: both are
`∀ r, 1 ≤ r → r < kf → 2τ(r+1)·#good_r ≤ Σ_{good_r} pair/|E_y|`. -/
theorem avgPairWeak231_of_weightedAt279 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hW : WeightedAt kf)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  obtain ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
    hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩ := hprod
  intro r hr1 hrkf
  exact hW X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf

/-- **Produced-tuple signed-main hypothesis** (`SignedMainAtProduced279`):
Sub263's `hInput` shape — at every produced tuple, for every `D` with
Chang tail `≤ α/2` outside `closure(D)` and `TailGain217` at `D`,
`SignedMainInput257` at `D`:
`-((1/4)·α·τ(r)·#good_r) ≤ Re(errSumPart_{M_D∖{0}})` for `1 ≤ r < kf`. -/
def SignedMainAtProduced279 (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
    ∀ D : Finset (AddChar (ZMod N) ℂ),
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2) →
      TailGain217 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D →
      SignedMainInput257 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D

/-- **`SignedMainInput257` at produced tuples ⇒ `WeightedAt kf`, for
every `kf` (no threshold).** Via Sub263
`avgPairWeak231_of_signedMainInput257_at_produced` (which internally
uses the single `D219` from Sub219 `tailGain217_at_produced219`, the
proven `TailGain217` half, and `αK ≥ 8`) and the verbatim identification
of its conclusion `AvgPairWeak231` with the `WeightedAt` consequent. -/
theorem weightedAt_of_signedMain279 {kf : ℕ}
    (hInput : SignedMainAtProduced279 kf) :
    WeightedAt kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  haveI := instN
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
  have hAvg := avgPairWeak231_of_signedMainInput257_at_produced hprod
    (fun D h1 h2 => hInput hprod D h1 h2)
  exact hAvg r hr1 hrkf

/-- **Existential-`D` sharpening**: one admissible `D` per produced
tuple (Chang tail `≤ α/2`, `TailGain217`, `SignedMainInput257` at that
`D`) suffices — e.g. `D = D219` from Sub219
`tailGain217_at_produced219` once `SignedMainInput257(D219)` is known.
This is the sharp form consumed by Sub263 §2. -/
theorem weightedAt_of_signedMainExists279 {kf : ℕ}
    (hInput : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      ∃ D : Finset (AddChar (ZMod N) ℂ),
        (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2) ∧
        TailGain217 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) D ∧
        SignedMainInput257 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) D) :
    WeightedAt kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  haveI := instN
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
  obtain ⟨D, hDtail, hTailGain, hSigned⟩ := hInput hprod
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hαK8 : (8 : ℝ)
      ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * (8 * Real.exp (363 * (kf : ℝ))) :=
    eight_le_alpha_mul_K216 hk88 hk2 (density_of_produced215 hprod)
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hPart := partLower257_of_signedMainInput257 hτpos hKpos hSigned
  exact avgPairWeak_level_of_partLower257 hNodd hSpos hτpos hKpos hr1 D
    hDtail hαK8 (hPart r hr1 hrkf) (hTailGain r hr1 hrkf)

/-- **Eventual wrapper**: `∃ W, (SignedMainInput257 at produced tuples,
all large `kf`) → ∀ kf ≥ W, WeightedAt kf`, with `W = 0` explicit —
no threshold on `kf` is needed for this implication. (The `∃ W`
form matches what `Sub366Bridge.integer_bound` consumes; here the
antecedent is `SignedMainAtProduced279`, not KM — see §2/§4.) -/
theorem weightedAt_eventual279
    (hInput : ∀ kf : ℕ, SignedMainAtProduced279 kf) :
    ∃ W : ℕ, ∀ kf ≥ W, WeightedAt kf :=
  ⟨0, fun kf _ => weightedAt_of_signedMain279 (hInput kf)⟩

/-- **Sub261 per-level route also suffices**: a per-level fibre-pair
input `PerLevelFibrePair256 lam` at loss `0 < lam ≤ K = 8exp(363kf)`
at each produced tuple (e.g. `lam = (Dd kf)^(C1+2)` from `UniformInt`
via Sub261 `perLevel_of_uniform256`) implies `WeightedAt kf`
termwise, with no signed-main input. -/
theorem weightedAt_of_perLevel279 {kf : ℕ}
    (hInput : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      ∃ lam : ℝ, 0 < lam ∧ lam ≤ 8 * Real.exp (363 * (kf : ℝ)) ∧
        Erdos787Analytic.Sub261GapFibreFix.PerLevelFibrePair256
          lam (X''.image f)) :
    WeightedAt kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  haveI := instN
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
  obtain ⟨lam, hlampos, hlamK, hper⟩ := hInput hprod
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hAvg : AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) :=
    Erdos787Analytic.Sub261GapFibreFix.avgPairWeak256_of_perLevel
      hτpos hKpos hlampos hlamK hper
  exact hAvg r hr1 hrkf

/-! ## §2. The absolute bound for the averaged signed main, and its loss -/

/-- `Σ_{ψ∈Φ}‖Ŝ(ψ+ψ)‖ ≤ |S|` for odd `N` and any `Φ`: doubling is
injective on the dual group, `‖Ŝ‖ ≤ α` (Sub217
`norm_fourierCoeff_ind215_le217`), and there are `N` characters. -/
theorem sum_norm_doubled_le279 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (Φ : Finset (AddChar (ZMod N) ℂ)) :
    (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖) ≤ (S.card : ℝ) := by
  classical
  have hinj : Function.Injective (fun ψ : AddChar (ZMod N) ℂ => ψ + ψ) :=
    addChar_add_self_injective215 hNodd
  have himage : (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖)
      = ∑ φ ∈ Φ.image (fun ψ : AddChar (ZMod N) ℂ => ψ + ψ),
          ‖fourierCoeff (ind215 S) φ‖ := by
    rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
  rw [himage]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun φ _ _ => norm_nonneg _)) ?_
  have hcard : Fintype.card (AddChar (ZMod N) ℂ) = N := by
    rw [AddChar.card_eq, ZMod.card N]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  calc (∑ φ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 S) φ‖)
      ≤ ∑ _φ : AddChar (ZMod N) ℂ, (S.card : ℝ) / (N : ℝ) :=
        Finset.sum_le_sum fun φ _ => norm_fourierCoeff_ind215_le217 S φ
    _ = (S.card : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        field_simp

/-- **Absolute averaged bound (swap form)**: for any character set `Φ`,
`‖errSumPart_Φ‖ ≤ N²·Σ_{ψ∈Φ}‖Ŝ(ψ+ψ)‖·B_ψ` with
`B_ψ = specB215 S τ₁ K r ψ = Σ_{good_r}|Ê_y(ψ)|²/|E_y|`. Proof:
triangle inequality per fibre (`norm_errPart215_le`) and swapping the
`y`- and `ψ`-sums. -/
theorem norm_errSumPart_le279 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) (Φ : Finset (AddChar (ZMod N) ℂ)) :
    ‖errSumPart215 S τ₁ K r Φ‖
      ≤ (N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
          * specB215 S τ₁ K r ψ := by
  classical
  have hswap : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
          * ((N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
              * ‖fourierCoeff
                  (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2))
      = (N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
          * specB215 S τ₁ K r ψ := by
    unfold specB215
    calc (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
            * ((N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
                * ‖fourierCoeff
                    (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2))
        = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ∑ ψ ∈ Φ, ((N : ℝ) ^ 2 * ‖fourierCoeff (ind215 S) (ψ + ψ)‖)
              * (‖fourierCoeff
                    (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
                / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          conv_lhs => rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [div_eq_mul_inv]
          ring
      _ = ∑ ψ ∈ Φ, ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((N : ℝ) ^ 2 * ‖fourierCoeff (ind215 S) (ψ + ψ)‖)
              * (‖fourierCoeff
                    (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
                / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) :=
          Finset.sum_comm
      _ = ∑ ψ ∈ Φ, ((N : ℝ) ^ 2 * ‖fourierCoeff (ind215 S) (ψ + ψ)‖)
            * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                ‖fourierCoeff
                    (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
                  / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := by
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [Finset.mul_sum]
      _ = (N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
            * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                ‖fourierCoeff
                    (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
                  / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          ring
  unfold errSumPart215
  refine le_trans (norm_sum_le _ _) ?_
  rw [← hswap]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [norm_mul]
  have hnorminv : ‖(((((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ : ℝ) : ℂ)‖
      = (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ := by simp
  rw [hnorminv]
  exact mul_le_mul_of_nonneg_left (norm_errPart215_le S _ Φ) (by positivity)

/-- **Crude absolute bound**: `‖errSumPart_Φ‖ ≤ |S|^{r+3}/τ(r)` for any
`Φ` (`1 ≤ r`, `S` nonempty, odd `N`). Via `B_ψ ≤ A_r(ψ)/τ(r)`
(Sub219 `specB219_le_A219_div219`), the crude
`A_r(ψ) ≤ |S|^{r+2}/N²` (Sub219 `A219_le_crude219`), and
`Σ_{ψ∈Φ}‖Ŝ(2ψ)‖ ≤ |S|` (`sum_norm_doubled_le279`). No `η`-gain is
available inside `M_D`: this bound is worst-case over all `Φ ⊆ univ`. -/
theorem norm_errSumPart_main_le279 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (hSpos : 0 < S.card) (τ₁ K : ℝ)
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (Φ : Finset (AddChar (ZMod N) ℂ)) :
    ‖errSumPart215 S τ₁ K r Φ‖
      ≤ (S.card : ℝ) ^ (r + 3) / Sub44Propagation.tau44 τ₁ K r := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hspos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hB : ∀ ψ : AddChar (ZMod N) ℂ,
      specB215 S τ₁ K r ψ
        ≤ ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2)
          / Sub44Propagation.tau44 τ₁ K r := by
    intro ψ
    refine le_trans (specB219_le_A219_div219 hτ₁pos hKpos hr ψ) ?_
    exact (div_le_div_iff_of_pos_right hτpos).mpr (A219_le_crude219 S r ψ)
  have hsumΦ := sum_norm_doubled_le279 hNodd S Φ
  refine le_trans (norm_errSumPart_le279 S τ₁ K r Φ) ?_
  have hstep1 : (N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
        * specB215 S τ₁ K r ψ
      ≤ (N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
          * (((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2)
            / Sub44Propagation.tau44 τ₁ K r) :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun ψ _ =>
        mul_le_mul_of_nonneg_left (hB ψ) (norm_nonneg _)) (by positivity)
  refine le_trans hstep1 ?_
  have heq : (N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
        * (((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2)
          / Sub44Propagation.tau44 τ₁ K r)
      = ((S.card : ℝ) ^ (r + 2) / Sub44Propagation.tau44 τ₁ K r)
        * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ := by
    rw [← Finset.sum_mul]
    field_simp
  rw [heq]
  calc ((S.card : ℝ) ^ (r + 2) / Sub44Propagation.tau44 τ₁ K r)
        * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
      ≤ ((S.card : ℝ) ^ (r + 2) / Sub44Propagation.tau44 τ₁ K r)
          * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsumΦ (by positivity)
    _ = (S.card : ℝ) ^ (r + 3) / Sub44Propagation.tau44 τ₁ K r := by
        conv_rhs => rw [show r + 3 = (r + 2) + 1 from rfl, pow_succ]
        rw [div_mul_eq_mul_div]

/-- **Conversion loss at produced tuples**: the crude absolute bound
`|S|^{r+3}/τ(r)` exceeds the `SignedMainInput257` allowance
`(1/4)·α·τ(r)·#good_r` by a factor `≥ 4·|S|`:
`allowance · (4|S|) ≤ |S|^{r+3}/τ(r)`. Proof: `α ≤ 1`, `τ(r) ≤ |S|`
(`tau1Canon_le_card` + `τ(r) = τ₁/(2K)^{r-1} ≤ τ₁`), and
`#good_r ≤ |S|^r` (Sub214 `card_goodPrefixes_le214`), so
`α·τ(r)²·#good_r ≤ |S|^{r+2}`. Holds for every `D` (the crude bound is
`Φ`-uniform) and every `1 ≤ r < kf` at a produced tuple. -/
theorem allowance_mul_card_le_absBound279 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {r : ℕ} (hr : 1 ≤ r) (_hrkf : r < kf) :
    (((1 / 4) * (((X''.image f).card : ℝ) / (N : ℝ))
        * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) r
        * ((goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ))
      * (4 * ((X''.image f).card : ℝ)))
    ≤ ((X''.image f).card : ℝ) ^ (r + 3)
      / Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) r := by
  classical
  set S : Finset (ZMod N) := X''.image f with hSdef
  set τ₁ : ℝ := Sub57FinalAssembly.tau1Canon S with hτ₁def
  set K0 : ℝ := 8 * Real.exp (363 * (kf : ℝ)) with hK0def
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hspos : (0 : ℝ) < (S.card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        hNpos
    linarith [hpos, hdens]
  have hSpos : 0 < S.card := by exact_mod_cast hspos
  have hτ₁pos : 0 < τ₁ := Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : 0 < K0 := by positivity
  have hτpos : 0 < Sub44Propagation.tau44 τ₁ K0 r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hτle : Sub44Propagation.tau44 τ₁ K0 r ≤ (S.card : ℝ) := by
    have h2K1 : (1 : ℝ) ≤ 2 * K0 := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
        Real.one_le_exp (by positivity)
      rw [hK0def]
      linarith [hexp1]
    refine le_trans ?_ Sub57FinalAssembly.tau1Canon_le_card
    unfold Sub44Propagation.tau44
    exact div_le_self hτ₁pos.le (one_le_pow₀ h2K1)
  have hsleN : (S.card : ℝ) ≤ (N : ℝ) := by
    have hle : S.card ≤ N := by
      have h := Finset.card_le_card (Finset.subset_univ S)
      simpa [ZMod.card N] using h
    exact_mod_cast hle
  have hα1 : (S.card : ℝ) / (N : ℝ) ≤ 1 :=
    div_le_one_of_le₀ hsleN hNpos.le
  have hGle : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K0) r).card : ℝ)
      ≤ (S.card : ℝ) ^ r := by
    have h := Sub214OffDiag.card_goodPrefixes_le214 S
      (Sub44Propagation.tau44 τ₁ K0) r
    have hcast : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K0) r).card : ℝ)
        ≤ ((S.card ^ r : ℕ) : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_pow] at hcast
  -- key: α·τ²·#good ≤ |S|^{r+2}
  have hkey : ((S.card : ℝ) / (N : ℝ))
        * (Sub44Propagation.tau44 τ₁ K0 r) ^ 2
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K0) r).card : ℝ)
      ≤ (S.card : ℝ) ^ (r + 2) := by
    have hτ2 : (Sub44Propagation.tau44 τ₁ K0 r) ^ 2 ≤ (S.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ hτpos.le hτle 2
    have hGnn : (0 : ℝ)
        ≤ ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K0) r).card : ℝ) :=
      Nat.cast_nonneg _
    calc ((S.card : ℝ) / (N : ℝ))
          * (Sub44Propagation.tau44 τ₁ K0 r) ^ 2
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K0) r).card : ℝ)
        ≤ (1 * (Sub44Propagation.tau44 τ₁ K0 r) ^ 2)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K0) r).card : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hα1 (sq_nonneg _)) hGnn
      _ ≤ (1 * (S.card : ℝ) ^ 2)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K0) r).card : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hτ2 (by norm_num)) hGnn
      _ ≤ (1 * (S.card : ℝ) ^ 2) * (S.card : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left hGle (by positivity)
      _ = (S.card : ℝ) ^ (r + 2) := by
          rw [one_mul, ← pow_add, show (2 + r) = r + 2 by omega]
  -- multiply through by τ(r) > 0
  have hmul : (((1 / 4) * ((S.card : ℝ) / (N : ℝ))
        * Sub44Propagation.tau44 τ₁ K0 r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K0) r).card : ℝ))
      * (4 * (S.card : ℝ))) * Sub44Propagation.tau44 τ₁ K0 r
      ≤ (S.card : ℝ) ^ (r + 3) := by
    have e : (((1 / 4) * ((S.card : ℝ) / (N : ℝ))
          * Sub44Propagation.tau44 τ₁ K0 r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K0) r).card : ℝ))
        * (4 * (S.card : ℝ))) * Sub44Propagation.tau44 τ₁ K0 r
        = (((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K0 r) ^ 2
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K0) r).card : ℝ))
          * (S.card : ℝ) := by ring
    rw [e]
    calc (((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K0 r) ^ 2
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K0) r).card : ℝ))
          * (S.card : ℝ)
        ≤ (S.card : ℝ) ^ (r + 2) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hkey hspos.le
      _ = (S.card : ℝ) ^ (r + 3) := by
          conv_rhs => rw [show r + 3 = (r + 2) + 1 from rfl, pow_succ]
  have hfin : (((1 / 4) * ((S.card : ℝ) / (N : ℝ))
        * Sub44Propagation.tau44 τ₁ K0 r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K0) r).card : ℝ))
      * (4 * (S.card : ℝ)))
      ≤ (S.card : ℝ) ^ (r + 3) / Sub44Propagation.tau44 τ₁ K0 r :=
    (le_div_iff₀ hτpos).mpr hmul
  exact hfin

/-- **The absolute bound does not close**: whenever `#good_r > 0` (the
only case where the allowance is nonzero), the crude absolute bound
`|S|^{r+3}/τ(r)` is `> (1/4)ατ(r)#good_r`, indeed `≥ 4·exp(kf¹³/2048)`
times it at produced tuples (Sub227 `log|S| ≥ kf¹³/2048`). So no
triangle/absolute argument closing `SignedMainInput257` via
`B_ψ ≤ A_r(ψ)/τ(r)` and `A_r ≤ |S|^{r+2}/N²` can work, at any `kf`;
the recentring must be signed (cancellation inside `M_D`), which is
exactly `TripleTau218(D219)` / `SignedMainInput257(D219)`. -/
theorem absBound_exceeds_allowance_exp279 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {r : ℕ} (hr : 1 ≤ r) (hrkf : r < kf) :
    (((1 / 4) * (((X''.image f).card : ℝ) / (N : ℝ))
        * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) r
        * ((goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ))
      * (4 * Real.exp ((kf : ℝ) ^ 13 / 2048)))
    ≤ ((X''.image f).card : ℝ) ^ (r + 3)
      / Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) r := by
  classical
  have hratio := allowance_mul_card_le_absBound279 hprod hr hrkf
  have hlogS : (kf : ℝ) ^ 13 / 2048 ≤ Real.log ((X''.image f).card : ℝ) :=
    Erdos787Analytic.Sub227ProducedScale.log_card_ge_produced227 hprod
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hspos : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        hNpos
    linarith [hpos, hdens]
  have hexp : Real.exp ((kf : ℝ) ^ 13 / 2048) ≤ ((X''.image f).card : ℝ) :=
    (Real.le_log_iff_exp_le hspos).mp hlogS
  have hallow_nn : (0 : ℝ) ≤ (1 / 4) * (((X''.image f).card : ℝ) / (N : ℝ))
      * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) r
      * ((goodPrefixes (X''.image f)
          (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ) := by
    have hSpos : 0 < (X''.image f).card := by exact_mod_cast hspos
    have hτ₁pos : (0 : ℝ)
        < Sub57FinalAssembly.tau1Canon (X''.image f) :=
      Sub57FinalAssembly.tau1Canon_pos hSpos
    have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
    have hτ44nn : (0 : ℝ) ≤ Sub44Propagation.tau44
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) r :=
      (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg hspos.le hNpos.le)) hτ44nn) (Nat.cast_nonneg _)
  refine le_trans ?_ hratio
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hexp (by norm_num)) hallow_nn

/-! ## §3. The sharp absolute hypothesis that would close -/

/-- **Sharp absolute spectral bound** (`AbsMainBound279`): the weighted
`ℓ¹` bound `N²·Σ_{ψ∈M_D∖{0}}‖Ŝ(ψ+ψ)‖·B_ψ ≤ (1/4)ατ(r)#good_r` at levels
`1 ≤ r < kf`. This is exactly what a triangle-argument proof of
`SignedMainInput257` would need; §2 shows the provable crude bound
exceeds it by `≥ 4exp(kf¹³/2048)` at produced tuples, so this hypothesis
is itself essentially the signed-main content in absolute form. -/
def AbsMainBound279 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    (N : ℝ) ^ 2 * ∑ ψ ∈ (mainSet215 D).filter
        (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
        ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)

/-- `AbsMainBound279 ⇒ SignedMainInput257`: via
`norm_errSumPart_le279` and `-‖·‖ ≤ Re(·)`. -/
theorem signedMainInput257_of_absMainBound279 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} {D : Finset (AddChar (ZMod N) ℂ)}
    (hAbs : AbsMainBound279 (kf := kf) S τ₁ K D) :
    SignedMainInput257 (kf := kf) S τ₁ K D := by
  intro r hr1 hrkf
  have hnorm := norm_errSumPart_le279 S τ₁ K r
    ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))
  have hre : -‖errSumPart215 S τ₁ K r
        ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))‖
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re := by
    have habs := Complex.abs_re_le_norm (errSumPart215 S τ₁ K r
      ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)))
    have h2 := neg_abs_le (errSumPart215 S τ₁ K r
      ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re
    linarith [habs, h2]
  have hAbsr := hAbs r hr1 hrkf
  linarith [hnorm, hre, hAbsr]

/-! ## §4. What KM gives at produced tuples: level 0 only -/

/-- **KM's content at produced tuples is level-0 only**: `KMInput230le265 C`
(in the corrected `|T| ≤ M` form, Sub302) plus the budget
`C·(1000·log kf + 3000)¹² + 3 ≤ 363·kf` gives hp1 (Sub366
`hp1_restricted`, at the representatives `M = N`, `|T| = |S| ≤ N`), whose
entire signed Fourier content is the level-0 bound
`Re(err215 S S) ≥ |S|²/(8exp(363kf)) - α|S|² ≥ -α|S|²` (Sub263 §3):
one fibre `T = S`, all characters, essentially cancelling the main
term. It gives no `1 ≤ r` weighted bound over `good_r` and no bound
restricted to `M_{D219}` — so KM alone does not yield (2),
`SignedMainInput257`, hence does not yield `WeightedAt` by §1. -/
theorem km_level0_only279 {C : ℝ} (hC : 0 < C) (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hk2 : 2 ≤ kf)
    (hbudget : C * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (((X''.image f).card : ℝ)) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (X''.image f)
      ∧ -((((X''.image f).card : ℝ) / (N : ℝ))
          * (((X''.image f).card : ℝ)) ^ 2)
        ≤ (err215 (X''.image f) (X''.image f)).re := by
  have hp1 := hp1_restricted hC hKM hk2 hbudget hprod
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, _hXpne,
    _hthrXp, _hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound, hNodd⟩ := hprod
  exact ⟨hp1, (re_err215_self_ge_of_hp1_257 hNodd (X''.image f) hp1).2⟩

/-- **Fourth moment, KM-independent upper bound**:
`Σ_ψ‖Ŝψ‖⁴ ≤ α³`. Proof: `‖Ŝ‖ ≤ α` (Sub217) gives
`‖Ŝ‖⁴ = ‖Ŝ‖²·‖Ŝ‖² ≤ α²‖Ŝ‖²`, summed via Parseval
`Σ‖Ŝ‖² = α` (Sub215 `sum_norm_sq_coeff_ind215`). KM lower-bounds
midpoint triples (hence energy-type quantities from below), so no
upper bound on `max_ψ|Ŝψ|` better than this trivial one can be extracted
from KM + Parseval: `max|Ŝ|² ≤ (Σ|Ŝ|⁴)^{1/2}` needs an *upper* bound on
`Σ|Ŝ|⁴`, and the best available is `α³`, independent of KM. -/
theorem sum_norm_pow_four_le279 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (∑ ψ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 S) ψ‖ ^ 4)
      ≤ (((S.card : ℝ) / (N : ℝ))) ^ 3 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hterm : ∀ ψ : AddChar (ZMod N) ℂ,
      ‖fourierCoeff (ind215 S) ψ‖ ^ 4
        ≤ (((S.card : ℝ) / (N : ℝ))) ^ 2
          * ‖fourierCoeff (ind215 S) ψ‖ ^ 2 := by
    intro ψ
    have hle := norm_fourierCoeff_ind215_le217 S ψ
    have h2 : ‖fourierCoeff (ind215 S) ψ‖ ^ 2
        ≤ (((S.card : ℝ) / (N : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    calc ‖fourierCoeff (ind215 S) ψ‖ ^ 4
        = ‖fourierCoeff (ind215 S) ψ‖ ^ 2
            * ‖fourierCoeff (ind215 S) ψ‖ ^ 2 := by ring
      _ ≤ (((S.card : ℝ) / (N : ℝ))) ^ 2
            * ‖fourierCoeff (ind215 S) ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  calc (∑ ψ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 S) ψ‖ ^ 4)
      ≤ ∑ ψ : AddChar (ZMod N) ℂ, (((S.card : ℝ) / (N : ℝ))) ^ 2
          * ‖fourierCoeff (ind215 S) ψ‖ ^ 2 :=
        Finset.sum_le_sum fun ψ _ => hterm ψ
    _ = (((S.card : ℝ) / (N : ℝ))) ^ 2
          * ∑ ψ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 S) ψ‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ = (((S.card : ℝ) / (N : ℝ))) ^ 3 := by
        rw [sum_norm_sq_coeff_ind215]
        ring

end Erdos787Analytic.Sub370WeightedAt

#print axioms Erdos787Analytic.Sub370WeightedAt.avgPairWeak231_of_weightedAt279
#print axioms Erdos787Analytic.Sub370WeightedAt.weightedAt_of_signedMain279
#print axioms Erdos787Analytic.Sub370WeightedAt.weightedAt_of_signedMainExists279
#print axioms Erdos787Analytic.Sub370WeightedAt.weightedAt_eventual279
#print axioms Erdos787Analytic.Sub370WeightedAt.weightedAt_of_perLevel279
#print axioms Erdos787Analytic.Sub370WeightedAt.sum_norm_doubled_le279
#print axioms Erdos787Analytic.Sub370WeightedAt.norm_errSumPart_le279
#print axioms Erdos787Analytic.Sub370WeightedAt.norm_errSumPart_main_le279
#print axioms Erdos787Analytic.Sub370WeightedAt.allowance_mul_card_le_absBound279
#print axioms Erdos787Analytic.Sub370WeightedAt.absBound_exceeds_allowance_exp279
#print axioms Erdos787Analytic.Sub370WeightedAt.signedMainInput257_of_absMainBound279
#print axioms Erdos787Analytic.Sub370WeightedAt.km_level0_only279
#print axioms Erdos787Analytic.Sub370WeightedAt.sum_norm_pow_four_le279
