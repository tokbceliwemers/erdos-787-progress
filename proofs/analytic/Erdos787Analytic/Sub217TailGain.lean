import Erdos787Analytic.Sub216L2Pair

/-!
# Sub217: TailGain216 (A) — crude maxB routes are provably impossible; sharp
remaining ΣB² inequality, its sufficiency, and the produced-scale numeric

Scratch only: `C:\Temp\opencode\sub217_tailgain.lean`. No edits to `proofs/`,
`verify_all.py`, `README`. No `lake build`, no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub217_tailgain.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports `Erdos787Analytic.Sub216L2Pair` (built olean). Definitions used
verbatim from Sub215/Sub216: `specB215` (`B_{r,ψ}`), `sum_out_specB216_le`
(`Σ_ψ B = #good_r/N`), `tailCS216`, `outSet216`, `TailGain216`, `tailTri216`.

## Verdict

(A) `TailGain216` is **not proved unconditionally, and the routes
1–5 in the task cannot prove it at any scale** (proved here, §4): with
`|2S| = |S|` for odd `N` (`Sub214 twoS38_card214`; `2S` is the dilate image,
not `S+S`), the crude max bound
`B_{r,ψ} ≤ (1/τ(r)) Σ_{all y}|Ê_y(ψ)|² ≤ |S|^{r+2}/(τ(r)N²)` (§1, via
`‖Ê_y(ψ)‖ ≤ |E_y|/N` per fibre and `Σ_{y∈univ^r}|E_y|² ≤ |S|^{r+2}` from
Sub214's exact second-moment identity) reduces `TailGain216` at level `r`
to the numeric condition `16·N²·|S|^{r+1} ≤ τ(r)³·#good_r` (§3), and the
triangle-improved tail to `2·N·|S|^{r+2} ≤ τ(r)²·#good_r` (§4). Both are
**false for every** `0 < |S| ≤ N`, `τ(r) ≤ |S|`, `#good_r ≤ |S|^r`
(`Sub214 card_goodPrefixes_le214`): e.g. `τ³·#good ≤ |S|^{r+3} ≤ N²|S|^{r+1}
< 16N²|S|^{r+1}`. So no lower bound on `#good_r` (route 3; note in
particular `#good_r ≥ Σ_{all y}|E_y|/|S|` is not available — the sum over
all `y` in Sub214 is `|S|^{r+1}` over `univ^r`, while `good_r` is the
pairwise-good subset of `S^r`) and no weakening of the maxB triangle can
save routes 1–5: the loss is the factor `≥ 16N²/|S|² = 16/α²`, before any
`τ(r)`, `#good_r` slack. Numerics (`sub217_numeric.py`, FFT brute force,
`K=20` labelled, `τ₁=tau1Canon`): the crude numeric ratio
`16N²|S|^{r+1}/(τ(r)³#good_r)` is `≥ 1.0×10⁴` in every case computed
(random/interval/subgroup), and the actual `max_{ψ∉M}B_ψ` is
`10⁻³…10⁻²¹` times the crude bound for random `S`.

What is proved (§§1–3, 5):

* the crude maxB chain itself (§1–§2):
  `Σ_{ψ∉M_D} B_{r,ψ}² ≤ (|S|^{r+2}/(τ(r)N²))·(#good_r/N)` and
  `Σ_{ψ∉M_D} B_{r,ψ} ≤ (|S|^{r+2}/(τ(r)N²))·N`, hence
  `TailTri216 ≤ |S|^{r+3}/(2τ(r))`;
* the **exact sharp remaining inequality** `SumSqB217` (§3):
  `Σ_{ψ∉M_D} B_{r,ψ}² ≤ α·τ(r)²·#good_r²/(16N⁴)` at levels `1 ≤ r`
  (equivalently `TailGain216` squared), with a Lean proof that it implies
  `TailGain216` at that level (`tailCS_le_of_sumSqB217_level`), hence
  verbatim `TailGain216` (∀ `r ≥ 1`) from `SumSqB217`, and the
  levels-`1≤r<kf` form `TailGain217` from the level form. The crude
  numeric above would imply `SumSqB217` (`sumSqB217_of_crudeNumeric217`)
  but is always false (§4);
* the **random-model bound** `Σ_{ψ∉M_D} B² ≤ #good_r²/N³` (`ModelSq217`,
  hypothesis, not proved): numerics give
  `Σ_{out}B²/(#good²/N³) = 1.000–1.07` for random `S` at every level
  computed (`r ≤ 7`, `|S| = 50, 500`), and `≈0` for interval/subgroup
  (outside mass zero). Under `ModelSq217`, `TailGain` at level `r`
  follows from the pure numeric condition `16N² ≤ |S|·τ(r)²`
  (`tailCS_le_of_modelSq217_level`, proved), because then
  `TailCS² ≤ N⁴α·#good²/N³ = |S|·#good² ≤ α²τ(r)²#good²/16`;
* that numeric condition at produced tuples, levels `1 ≤ r < kf`
  (`sixteen_mul_sq_le_at_produced217`, §5): from `log N ≥ kf¹³`
  (`log_N_ge_kf13_of_produced217`, via Sub83
  `sub83_k_pow13_le_log_N_of_threshold_le_mul_card` applied to
  `ProducedTuple209` fields `hthrXp/hXsub/hhalf/hf`), density in the
  form `α ≥ exp(-363·kf)` (from Sub216 `eight_le_alpha_mul_K216`:
  `α·8exp(363kf) ≥ 8`), and `τ₁ ≥ |S|/(2K)` modulo the flagged
  `InitFirstOrWeak196` (Sub215 `tau1Canon_ge_of_produced215`, assumed
  verbatim), giving `τ(r) ≥ |S|/(2K)^r`. Taking logs:
  `log(16N²) ≤ log|S| + 2log τ(r)` reduces to
  `kf¹³ ≥ 726·kf² + O(kf)`, true with huge margin at `kf ≥ 2¹⁰`
  (produced: `kf ≥ 2⁸⁸`, `hk88_of_threshold215`). The abstract log lemma
  is `sixteen_mul_sq_le_s_mul_tau_sq217`.

So at produced scale, (A) at levels `1 ≤ r < kf` is reduced to exactly
`ModelSq217` (uniform spread of `B_{r,·}` outside the Chang span;
equivalently the sharp `SumSqB217`, which is weaker by the factor
`ατ(r)²N/(16)` ≪ 1 at produced scale). `ModelSq217`/`SumSqB217` are
**not** proved here from `hp1`/density: they are false at small scales
(random `|S|=50`, `K=20`: `TailCS/(¼ατ#good) = 352, 1.4×10⁴, 5.6×10⁵` at
`r = 1,2,3`, growing like `(2K)^r/(α√|S|)` — see `sub217_numeric.py`),
and for the verbatim ∀`r≥1` form of `TailGain216` they fail at large
`r` at every fixed scale (random `r ≤ 7` ratio `1.3×10¹²`, growing
`(2K)^r`); at produced scale the model ratio is
`≤ exp(-kf¹³/2 + O(kf²))` (log-model in the numeric script, exact
integer `kf = 2⁸⁸`: bound/`kf¹³ = -0.500000`), while the crude route
fails by `≥ 10^{315·kf}`. A proof of `ModelSq217` would need an energy
bound for the fibres `E_y` outside the Chang span (the quadruple count
`Σ_ψ B_ψ² = N⁻³ Σ_{y,z} Q(y,z)/(|E_y||E_z|)` with
`Q(y,z) = #{a+b=a'+b'}` is `O(1)`-sharp for random `S` but the
all-`ψ` triangle/`Q ≤ |E_y||E_z|·min(|E_y|,|E_z|)` bound loses exactly
the `|S|` factor above, and for structured `S` the mass sits inside
`M_D` — outside-spread is the genuinely remaining input, as in Sub216).

Level `0` is free as in Sub214/Sub215/Sub216 and is not treated here.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub217TailGain

set_option maxRecDepth 8192

/-! ## §1. Crude maxB bound: per-fibre Fourier bound and second moment -/

/-- Per-fibre bound `‖Ê_T(ψ)‖ ≤ |T|/N` (triangle inequality over `T`,
via Sub215 `sum_mem_char_eq`). -/
theorem norm_fourierCoeff_ind215_le217 {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    ‖fourierCoeff (ind215 T) ψ‖ ≤ (T.card : ℝ) / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have h := sum_mem_char_eq T ψ
  have hnormN : ‖(N : ℂ)‖ = (N : ℝ) := by simp
  have hconj : ‖(starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)‖
      = ‖fourierCoeff (ind215 T) ψ‖ := by simp
  have hle : (N : ℝ) * ‖fourierCoeff (ind215 T) ψ‖ ≤ (T.card : ℝ) := by
    have h1 : ‖∑ a ∈ T, ψ a‖ ≤ (T.card : ℝ) := by
      refine le_trans (norm_sum_le T (fun a => ψ a)) ?_
      simp [AddChar.norm_apply]
    rw [h] at h1
    rw [norm_mul, hnormN, hconj] at h1
    exact h1
  rw [le_div_iff₀ hNpos]
  linarith [hle]

/-- **Second moment bound over all tuples**: `Σ_{y∈univ^r} |E_y|² ≤ |S|^{r+2}`,
from Sub214's exact identity `Σ_y|E_y|² = Σ_{a,b∈S}|(2S-a)∩(2S-b)|^r` and
`|intersection| ≤ |2S| ≤ |S|`. -/
theorem sum_sq_card_extSet_le217 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) :
    (∑ y : Fin r → ZMod N, ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)
      ≤ (S.card : ℝ) ^ (r + 2) := by
  classical
  have hnat := Sub214OffDiag.sum_sq_card_extSet38_univ214 S r
  have hcast : (∑ y : Fin r → ZMod N, ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)
      = ∑ ab ∈ S ×ˢ S, ((((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - ab.1)
          ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - ab.2)).card : ℝ)) ^ r := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hnat
    push_cast at h
    exact h
  rw [hcast]
  have hterm : ∀ ab ∈ S ×ˢ S,
      ((((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - ab.1)
          ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - ab.2)).card : ℝ)) ^ r
        ≤ (S.card : ℝ) ^ r := by
    intro ab _
    apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ r
    have h1 : ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - ab.1)
        ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - ab.2)).card ≤ S.card := by
      refine le_trans (Finset.card_le_card Finset.inter_subset_left) ?_
      refine le_trans Finset.card_image_le ?_
      unfold Sub38ExtensionEnergy.twoS38
      exact Finset.card_image_le
    exact_mod_cast h1
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
  push_cast
  refine le_of_eq ?_
  rw [pow_add]
  ring

/-- `Σ_{y∈univ^r} ‖Ê_y(ψ)‖² ≤ |S|^{r+2}/N²` (per-fibre bound summed). -/
theorem sum_norm_sq_fourier_ext_le217 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (ψ : AddChar (ZMod N) ℂ) :
    (∑ y : Fin r → ZMod N,
        ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2)
      ≤ (S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  calc (∑ y : Fin r → ZMod N,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2)
      ≤ ∑ y : Fin r → ZMod N,
          (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / (N : ℝ)) ^ 2 :=
        Finset.sum_le_sum (fun y _ =>
          pow_le_pow_left₀ (norm_nonneg _)
            (norm_fourierCoeff_ind215_le217 _ ψ) 2)
    _ = (∑ y : Fin r → ZMod N,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro y _
          rw [div_pow]
    _ ≤ (S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2 :=
        (div_le_div_iff_of_pos_right (pow_pos hNpos 2)).mpr
          (sum_sq_card_extSet_le217 S r)

/-- **Crude maxB bound** (route 1): `B_{r,ψ} ≤ |S|^{r+2}/(τ(r)·N²)` for
every `ψ`, levels `1 ≤ r`. Via `|E_y| ≥ τ(r)` on good fibres and
extending the sum to all `y ∈ univ^r`. -/
theorem specB_le_crude217 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) {r : ℕ} (hr : 1 ≤ r) (ψ : AddChar (ZMod N) ℂ) :
    specB215 S τ₁ K r ψ
      ≤ (S.card : ℝ) ^ (r + 2) / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hτpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        ≤ ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
          / Sub44Propagation.tau44 τ₁ K r :=
    fun y hy => div_le_div_of_nonneg_left (sq_nonneg _) hτpos
      (Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy)
  unfold specB215
  calc (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
            / Sub44Propagation.tau44 τ₁ K r :=
        Finset.sum_le_sum hterm
    _ = (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2)
          / Sub44Propagation.tau44 τ₁ K r := by rw [Finset.sum_div]
    _ ≤ (∑ y : Fin r → ZMod N,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2)
          / Sub44Propagation.tau44 τ₁ K r :=
        (div_le_div_iff_of_pos_right hτpos).mpr
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun y _ _ => sq_nonneg _))
    _ ≤ ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2) / Sub44Propagation.tau44 τ₁ K r :=
        (div_le_div_iff_of_pos_right hτpos).mpr (sum_norm_sq_fourier_ext_le217 S r ψ)
    _ = (S.card : ℝ) ^ (r + 2) / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2) := by
          rw [div_div, mul_comm]

/-! ## §2. Σ_{∉M}B² and Σ_{∉M}B via the crude maxB bound (routes 1–2, 5) -/

/-- `Σ_{ψ∉M_D} B_{r,ψ}² ≤ maxB_crude · (#good_r/N)` (route 2, via Sub216
`sum_out_specB216_le`). -/
theorem sum_sq_out_specB_le217 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
      ≤ ((S.card : ℝ) ^ (r + 2) / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2))
        * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hτpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hmaxnn : (0 : ℝ) ≤ (S.card : ℝ) ^ (r + 2)
      / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2) :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg hτpos.le (pow_nonneg hNpos.le 2))
  calc (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
      = ∑ ψ ∈ outSet216 D, specB215 S τ₁ K r ψ * specB215 S τ₁ K r ψ :=
        Finset.sum_congr rfl (fun ψ _ => pow_two _)
    _ ≤ ∑ ψ ∈ outSet216 D,
          ((S.card : ℝ) ^ (r + 2) / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2))
            * specB215 S τ₁ K r ψ :=
        Finset.sum_le_sum (fun ψ _ =>
          mul_le_mul_of_nonneg_right (specB_le_crude217 hτ₁pos hKpos hr ψ)
            (specB215_nonneg S τ₁ K r ψ))
    _ = ((S.card : ℝ) ^ (r + 2) / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2))
          * ∑ ψ ∈ outSet216 D, specB215 S τ₁ K r ψ := by
          rw [Finset.mul_sum]
    _ ≤ ((S.card : ℝ) ^ (r + 2) / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2))
          * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (sum_out_specB216_le hSpos hτ₁pos hKpos r D) hmaxnn

/-- `Σ_{ψ∉M_D} B_{r,ψ} ≤ maxB_crude · N` (route 5). -/
theorem sum_out_specB_le_crude_mul_N217 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    (∑ ψ ∈ outSet216 D, specB215 S τ₁ K r ψ)
      ≤ ((S.card : ℝ) ^ (r + 2) / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2)) * (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hτpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hmaxnn : (0 : ℝ) ≤ (S.card : ℝ) ^ (r + 2)
      / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2) :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg hτpos.le (pow_nonneg hNpos.le 2))
  have hcard : (outSet216 D).card ≤ N := by
    have h := Finset.card_le_card (Finset.subset_univ (outSet216 D))
    rw [Finset.card_univ, AddChar.card_eq, ZMod.card N] at h
    exact h
  calc (∑ ψ ∈ outSet216 D, specB215 S τ₁ K r ψ)
      ≤ ∑ _ψ ∈ outSet216 D,
          (S.card : ℝ) ^ (r + 2) / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2) :=
        Finset.sum_le_sum (fun ψ _ => specB_le_crude217 hτ₁pos hKpos hr ψ)
    _ = ((S.card : ℝ) ^ (r + 2) / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2))
          * ((outSet216 D).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ((S.card : ℝ) ^ (r + 2) / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hmaxnn

/-! ## §3. Sharp remaining inequality `SumSqB217`, model bound, sufficiency -/

/-- **Sharp remaining inequality** (the exact squared form of
`TailGain216`): `Σ_{ψ∉M_D} B_{r,ψ}² ≤ α·τ(r)²·#good_r²/(16N⁴)` at levels
`1 ≤ r`. -/
def SumSqB217 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
      ≤ (((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K r) ^ 2
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2)
        / (16 * (N : ℝ) ^ 4)

/-- Levels form of (A) actually consumed downstream (Sub216 uses `r < kf`). -/
def TailGain217 {kf : ℕ} {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    tailCS216 S τ₁ K r D
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)

/-- **Random-model spread bound** (hypothesis, not proved): `Σ_{ψ∉M_D}B² ≤
#good_r²/N³`. Numerics: ratio `≈1.0` for random `S`, `≈0` structured. -/
def ModelSq217 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
      ≤ ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2 / (N : ℝ) ^ 3

/-- Crude-route numeric condition (route 4): `16N²|S|^{r+1} ≤ τ(r)³#good_r`.
Proved false at every scale in §4. -/
def CrudeNumeric217 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    16 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1)
      ≤ (Sub44Propagation.tau44 τ₁ K r) ^ 3
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)

theorem tailCS216_sq217 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    (tailCS216 S τ₁ K r D) ^ 2
      = (N : ℝ) ^ 4 * ((S.card : ℝ) / (N : ℝ))
        * (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2) := by
  classical
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSumnn : (0 : ℝ) ≤ ∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2 :=
    Finset.sum_nonneg (fun ψ _ => sq_nonneg _)
  unfold tailCS216
  rw [mul_pow, mul_pow, Real.sq_sqrt hαnn, Real.sq_sqrt hSumnn]
  ring

theorem tailCS216_nonneg217 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    0 ≤ tailCS216 S τ₁ K r D := by
  unfold tailCS216
  exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- **Sharp ⇒ TailGain at a level** (squaring both sides). -/
theorem tailCS_le_of_sumSqB217_level {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ))
    (hS : (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
      ≤ (((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K r) ^ 2
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2)
        / (16 * (N : ℝ) ^ 4)) :
    tailCS216 S τ₁ K r D
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K r :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le
  have hRHSnn : (0 : ℝ) ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ))
      * Sub44Propagation.tau44 τ₁ K r
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hαnn) hτnn) (Nat.cast_nonneg _)
  have hsq : (tailCS216 S τ₁ K r D) ^ 2
      ≤ ((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) ^ 2 := by
    rw [tailCS216_sq217]
    have hstep : (N : ℝ) ^ 4 * ((S.card : ℝ) / (N : ℝ))
          * (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
        ≤ (N : ℝ) ^ 4 * ((S.card : ℝ) / (N : ℝ))
          * ((((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K r) ^ 2
              * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2)
            / (16 * (N : ℝ) ^ 4)) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg (pow_nonneg hNpos.le 4) hαnn)
    have heq : (N : ℝ) ^ 4 * ((S.card : ℝ) / (N : ℝ))
          * ((((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K r) ^ 2
              * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2)
            / (16 * (N : ℝ) ^ 4))
        = ((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) ^ 2 := by
      field_simp
      ring
    rw [heq] at hstep
    exact hstep
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (tailCS216_nonneg217 S τ₁ K r D), Real.sqrt_sq hRHSnn] at hsqrt

/-- `SumSqB217` (all levels `1 ≤ r`) implies verbatim `TailGain216`. -/
theorem tailGain216_of_sumSqB217 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) {D : Finset (AddChar (ZMod N) ℂ)}
    (hSharp : SumSqB217 S τ₁ K D) : TailGain216 S τ₁ K D :=
  fun r hr => tailCS_le_of_sumSqB217_level hτ₁pos hKpos r D (hSharp r hr)

/-- `SumSqB217` implies the levels form `TailGain217` (`1 ≤ r < kf`). -/
theorem tailGain217_of_sumSqB217 {kf : ℕ} {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) {D : Finset (AddChar (ZMod N) ℂ)}
    (hSharp : SumSqB217 S τ₁ K D) : TailGain217 (kf := kf) S τ₁ K D :=
  fun r hr _ => tailCS_le_of_sumSqB217_level hτ₁pos hKpos r D (hSharp r hr)

/-- **Model bound + numeric ⇒ TailGain at a level**: if
`Σ_{out}B² ≤ #good²/N³` and `16N² ≤ |S|·τ(r)²`, then
`TailCS ≤ ¼ατ(r)#good`. -/
theorem tailCS_le_of_modelSq217_level {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ))
    (hModel : (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
      ≤ ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2 / (N : ℝ) ^ 3)
    (hNum : 16 * (N : ℝ) ^ 2 ≤ (S.card : ℝ) * (Sub44Propagation.tau44 τ₁ K r) ^ 2) :
    tailCS216 S τ₁ K r D
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K r :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le
  have hsnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hRHSnn : (0 : ℝ) ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ))
      * Sub44Propagation.tau44 τ₁ K r
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hαnn) hτnn) (Nat.cast_nonneg _)
  have hsq : (tailCS216 S τ₁ K r D) ^ 2
      ≤ ((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) ^ 2 := by
    have hstep1 : (N : ℝ) ^ 4 * ((S.card : ℝ) / (N : ℝ))
          * (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
        ≤ (S.card : ℝ)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2 := by
      have h1 : (N : ℝ) ^ 4 * ((S.card : ℝ) / (N : ℝ))
            * (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
          ≤ (N : ℝ) ^ 4 * ((S.card : ℝ) / (N : ℝ))
            * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2 / (N : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hModel (mul_nonneg (pow_nonneg hNpos.le 4) hαnn)
      have heq : (N : ℝ) ^ 4 * ((S.card : ℝ) / (N : ℝ))
            * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2 / (N : ℝ) ^ 3)
          = (S.card : ℝ)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2 := by
        field_simp
      rw [heq] at h1
      exact h1
    have hstep2 : (S.card : ℝ)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2
        ≤ ((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) ^ 2 := by
      have heq2 : ((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) ^ 2
          = (((S.card : ℝ) / (N : ℝ)) ^ 2 * (Sub44Propagation.tau44 τ₁ K r) ^ 2 / 16)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2 := by ring
      rw [heq2]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hα2 : ((S.card : ℝ) / (N : ℝ)) ^ 2 = (S.card : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
        rw [div_pow]
      have hgoal : (S.card : ℝ) * (16 * (N : ℝ) ^ 2)
          ≤ (S.card : ℝ) ^ 2 * (Sub44Propagation.tau44 τ₁ K r) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hNum hsnn
        nlinarith [hmul]
      rw [hα2, div_mul_eq_mul_div, div_div,
        le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2 * 16)]
      nlinarith [hgoal]
    rw [tailCS216_sq217]
    exact le_trans hstep1 hstep2
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (tailCS216_nonneg217 S τ₁ K r D), Real.sqrt_sq hRHSnn] at hsqrt

/-- **Crude numeric ⇒ sharp** (the implication route 1–4 would need):
`CrudeNumeric217` implies `SumSqB217`, via `sum_sq_out_specB_le217`. -/
theorem sumSqB217_of_crudeNumeric217 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    {D : Finset (AddChar (ZMod N) ℂ)} (hCrude : CrudeNumeric217 S τ₁ K) :
    SumSqB217 S τ₁ K D := by
  classical
  intro r hr
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hspos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hGnn : (0 : ℝ) ≤ ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    Nat.cast_nonneg _
  by_cases hG0 : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) = 0
  · have h2 := sum_sq_out_specB_le217 hSpos hτ₁pos hKpos hr D
    rw [hG0] at h2
    simp at h2
    simp [hG0]
    exact h2
  · have hcardne : (goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card ≠ 0 := by
      intro hc
      apply hG0
      simp [hc]
    have hGpos : (0 : ℝ) < ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcardne
    have hkey1 : (S.card : ℝ) ^ (r + 2)
          / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2)
        ≤ (((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K r) ^ 2
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
          / (16 * (N : ℝ) ^ 3) := by
      rw [div_le_div_iff₀ (mul_pos hτpos (pow_pos hNpos 2)) (by positivity)]
      have hαN : ((S.card : ℝ) / (N : ℝ)) * (N : ℝ) = (S.card : ℝ) :=
        div_mul_cancel₀ _ hNne
      have hc := hCrude r hr
      have hc2 := mul_le_mul_of_nonneg_right hc (mul_nonneg hspos.le hNpos.le)
      have heqL : (S.card : ℝ) ^ (r + 2) * (16 * (N : ℝ) ^ 3)
          = (16 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1)) * ((S.card : ℝ) * (N : ℝ)) := by
        rw [pow_succ]
        ring
      have heqR : (((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K r) ^ 2
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
            * (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2)
          = ((Sub44Propagation.tau44 τ₁ K r) ^ 3
              * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
            * ((S.card : ℝ) * (N : ℝ)) := by
        field_simp
      rw [heqL, heqR]
      exact hc2
    refine le_trans (sum_sq_out_specB_le217 hSpos hτ₁pos hKpos hr D) ?_
    have hstep := mul_le_mul_of_nonneg_right hkey1 (div_nonneg hGnn hNpos.le)
    have heq2 : ((((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K r) ^ 2
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
          / (16 * (N : ℝ) ^ 3))
          * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ))
        = (((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K r) ^ 2
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2)
          / (16 * (N : ℝ) ^ 4) := by
      field_simp
    rw [heq2] at hstep
    exact hstep

/-! ## §4. Impossibility of the crude numerics at every scale; triangle tail -/

/-- Abstract impossibility (L² route): `16N²s^{r+1} ≤ τ³G` is false when
`0 < s ≤ N`, `0 ≤ τ ≤ s`, `0 ≤ G ≤ s^r`. -/
theorem not_crude_numeric217 {s N τ G : ℝ} {r : ℕ} (hs : 0 < s) (hsN : s ≤ N)
    (hτnn : 0 ≤ τ) (hτle : τ ≤ s) (hGnn : 0 ≤ G) (hGle : G ≤ s ^ r) :
    ¬ (16 * N ^ 2 * s ^ (r + 1) ≤ τ ^ 3 * G) := by
  intro hbad
  have hτ3 : τ ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hτnn hτle 3
  have hle1 : τ ^ 3 * G ≤ s ^ 3 * s ^ r :=
    mul_le_mul hτ3 hGle hGnn (pow_nonneg hs.le 3)
  have heq1 : s ^ 3 * s ^ r = s ^ (r + 1) * s ^ 2 := by
    rw [← pow_add, ← pow_add, show (3 + r) = (r + 3) by omega,
      show (r + 1 + 2) = (r + 3) by omega]
  have hle2 : s ^ (r + 1) * s ^ 2 ≤ s ^ (r + 1) * N ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsN 2) (pow_nonneg hs.le _)
  have hpos : 0 < s ^ (r + 1) * N ^ 2 :=
    mul_pos (pow_pos hs _) (pow_pos (lt_of_lt_of_le hs hsN) 2)
  have hlt : s ^ (r + 1) * N ^ 2 < 16 * N ^ 2 * s ^ (r + 1) := by
    nlinarith [hpos]
  linarith [hbad, hle1, heq1, hle2, hlt]

/-- Abstract impossibility (triangle route): `2N s^{r+2} ≤ τ²G` is false
when `0 < s`, `1 ≤ N`, `0 ≤ τ ≤ s`, `0 ≤ G ≤ s^r`. -/
theorem not_crude_numeric_triangle217 {s N τ G : ℝ} {r : ℕ} (hs : 0 < s) (hN1 : 1 ≤ N)
    (hτnn : 0 ≤ τ) (hτle : τ ≤ s) (hGnn : 0 ≤ G) (hGle : G ≤ s ^ r) :
    ¬ (2 * N * s ^ (r + 2) ≤ τ ^ 2 * G) := by
  intro hbad
  have hle1 : τ ^ 2 * G ≤ s ^ 2 * s ^ r :=
    mul_le_mul (pow_le_pow_left₀ hτnn hτle 2) hGle hGnn (pow_nonneg hs.le 2)
  have heq1 : s ^ 2 * s ^ r = s ^ (r + 2) := by
    rw [← pow_add, show (2 + r) = (r + 2) by omega]
  have hpos : 0 < s ^ (r + 2) := pow_pos hs _
  have hlt : s ^ (r + 2) < 2 * N * s ^ (r + 2) := by
    have h := mul_pos (show (0 : ℝ) < 2 * N - 1 by linarith) hpos
    nlinarith [h]
  linarith [hbad, hle1, heq1, hlt]

/-- At `S` with `τ₁ = tau1Canon S ≤ |S|` and `1 ≤ 2K`: the crude L² numeric
fails at every level `1 ≤ r`. -/
theorem not_crudeNumeric217_of_tau1Canon {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hSpos : 0 < S.card) {K : ℝ} (hKpos : 0 < K) (h2K : 1 ≤ 2 * K)
    (hτ₁le : Sub57FinalAssembly.tau1Canon S ≤ (S.card : ℝ)) :
    ∀ r : ℕ, 1 ≤ r →
      ¬ (16 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1)
        ≤ (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K r) ^ 3
          * ((goodPrefixes S (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) r).card : ℝ)) := by
  intro r _
  have hsleN : (S.card : ℝ) ≤ (N : ℝ) := by
    have hle : S.card ≤ N := by
      have h := Finset.card_le_card (Finset.subset_univ S)
      simpa [ZMod.card N] using h
    exact_mod_cast hle
  have hτle : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K r ≤ (S.card : ℝ) := by
    refine le_trans ?_ hτ₁le
    unfold Sub44Propagation.tau44
    exact div_le_self (Sub57FinalAssembly.tau1Canon_pos hSpos).le (one_le_pow₀ h2K)
  have hGle : ((goodPrefixes S
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) r).card : ℝ)
      ≤ (S.card : ℝ) ^ r := by
    have h := Sub214OffDiag.card_goodPrefixes_le214 S
      (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) r
    exact_mod_cast h
  exact not_crude_numeric217 (s := (S.card : ℝ)) (N := (N : ℝ))
    (τ := Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K r)
    (G := ((goodPrefixes S
      (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) r).card : ℝ))
    (by exact_mod_cast hSpos) hsleN
    (Sub44Propagation.tau44_pos (Sub57FinalAssembly.tau1Canon_pos hSpos) hKpos r).le
    hτle (Nat.cast_nonneg _) hGle

/-- Triangle tail bound via crude maxB: `TailTri216 ≤ |S|^{r+3}/(2τ(r))`. -/
theorem tailTri216_le_crude217 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    tailTri216 S τ₁ K r D ≤ (S.card : ℝ) ^ (r + 3) / (2 * Sub44Propagation.tau44 τ₁ K r) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hτpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hτne : Sub44Propagation.tau44 τ₁ K r ≠ 0 := hτpos.ne'
  have hαnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) / 2 :=
    div_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le) (by norm_num)
  have hfactor : (0 : ℝ) ≤ (N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ)) / 2) :=
    mul_nonneg (pow_nonneg hNpos.le 2) hαnn
  have hstep : tailTri216 S τ₁ K r D
      ≤ (N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ)) / 2)
        * (((S.card : ℝ) ^ (r + 2) / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2)) * (N : ℝ)) := by
    unfold tailTri216
    exact mul_le_mul_of_nonneg_left (sum_out_specB_le_crude_mul_N217 hτ₁pos hKpos hr D) hfactor
  have heq : (N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ)) / 2)
        * (((S.card : ℝ) ^ (r + 2) / (Sub44Propagation.tau44 τ₁ K r * (N : ℝ) ^ 2)) * (N : ℝ))
      = (S.card : ℝ) ^ (r + 3) / (2 * Sub44Propagation.tau44 τ₁ K r) := by
    have hpow : (S.card : ℝ) ^ (r + 3) = (S.card : ℝ) ^ (r + 2) * (S.card : ℝ) := by
      rw [show (r + 3) = (r + 2) + 1 from rfl, pow_succ]
    rw [hpow]
    field_simp
  exact le_trans hstep (le_of_eq heq)

/-- Triangle-improved tail would follow from `2N|S|^{r+2} ≤ τ(r)²#good_r`
— which `not_crude_numeric_triangle217` shows is always false. -/
theorem tailTri216_le_quarter_of_crude217 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (D : Finset (AddChar (ZMod N) ℂ))
    (hCrude : 2 * (N : ℝ) * (S.card : ℝ) ^ (r + 2)
      ≤ (Sub44Propagation.tau44 τ₁ K r) ^ 2
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) :
    tailTri216 S τ₁ K r D
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hτpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hτne : Sub44Propagation.tau44 τ₁ K r ≠ 0 := hτpos.ne'
  have hsnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  refine le_trans (tailTri216_le_crude217 hτ₁pos hKpos hr D) ?_
  have h1 : (S.card : ℝ) ^ (r + 2)
      ≤ (Sub44Propagation.tau44 τ₁ K r) ^ 2
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (2 * (N : ℝ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
    nlinarith [hCrude]
  have hpow : (S.card : ℝ) ^ (r + 3) = (S.card : ℝ) ^ (r + 2) * (S.card : ℝ) := by
    rw [show (r + 3) = (r + 2) + 1 from rfl, pow_succ]
  calc (S.card : ℝ) ^ (r + 3) / (2 * Sub44Propagation.tau44 τ₁ K r)
      = ((S.card : ℝ) ^ (r + 2) * (S.card : ℝ)) / (2 * Sub44Propagation.tau44 τ₁ K r) := by
        rw [hpow]
    _ ≤ (((Sub44Propagation.tau44 τ₁ K r) ^ 2
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (2 * (N : ℝ)))
          * (S.card : ℝ)) / (2 * Sub44Propagation.tau44 τ₁ K r) :=
        (div_le_div_iff_of_pos_right (mul_pos (by norm_num) hτpos)).mpr
          (mul_le_mul_of_nonneg_right h1 hsnn)
    _ = (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
          field_simp
          ring

/-! ## §5. Produced scale: `log N ≥ kf^13`, `α ≥ exp(-363kf)`, heuristic numeric -/

/-- `kf¹³ ≤ log N` at a produced tuple (Sub83 lemma applied to
`ProducedTuple209` fields). -/
theorem log_N_ge_kf13_of_produced217 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (kf : ℝ) ^ 13 ≤ Real.log (N : ℝ) := by
  obtain ⟨hdata, _, _, _, _, _, _, _, hthrXp, hXsub, hhalf, hf, _, _, _, _⟩ := hprod
  exact sub83_k_pow13_le_log_N_of_threshold_le_mul_card
    (hk88_of_threshold215 hdata).2 hXsub hhalf hf hthrXp

/-- `α ≥ exp(-363·kf)` at a produced tuple, from Sub216 `αK ≥ 8`. -/
theorem exp_neg_le_alpha_of_produced217 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    Real.exp (-(363 * (kf : ℝ))) ≤ ((X''.image f).card : ℝ) / (N : ℝ) := by
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have h8 := eight_le_alpha_mul_K216 hk88 hk2 (density_of_produced215 hprod)
  have hα : (8 : ℝ) / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ ((X''.image f).card : ℝ) / (N : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)))]
    exact h8
  have heq : (8 : ℝ) / (8 * Real.exp (363 * (kf : ℝ)))
      = (Real.exp (363 * (kf : ℝ)))⁻¹ := by
    field_simp
  rw [Real.exp_neg, ← heq]
  exact hα

/-- **Abstract produced-scale numeric** (log form): if `kf¹³ ≤ log N`,
`exp(-363kf) ≤ |S|/N`, `r ≤ kf`, and `τ(r) ≥ |S|/(2K)^r` with
`K = 8exp(363kf)`, then `16N² ≤ |S|·τ(r)²`. This is exactly the condition
under which the random-model bound `ModelSq217` implies `TailGain` at
level `r` (§3). Proof by logs: `log(16N²) ≤ log|S| + 2log τ(r)` reduces to
`kf¹³ ≥ 726kf² + O(kf)`. -/
theorem sixteen_mul_sq_le_s_mul_tau_sq217 {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ : ℝ} {r : ℕ}
    (hk10 : (2 : ℝ) ^ 10 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf) (hr : r ≤ kf)
    (hlogN : (kf : ℝ) ^ 13 ≤ Real.log (N : ℝ))
    (hαge : Real.exp (-(363 * (kf : ℝ))) ≤ (S.card : ℝ) / (N : ℝ))
    (hSpos : 0 < S.card)
    (hτge : (S.card : ℝ) / ((2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ r)
      ≤ Sub44Propagation.tau44 τ₁ (8 * Real.exp (363 * (kf : ℝ))) r) :
    16 * (N : ℝ) ^ 2
      ≤ (S.card : ℝ) * (Sub44Propagation.tau44 τ₁ (8 * Real.exp (363 * (kf : ℝ))) r) ^ 2 := by
  classical
  set Kf : ℝ := (kf : ℝ) with hKfdef
  set sR : ℝ := (S.card : ℝ) with hsdef
  set NR : ℝ := (N : ℝ) with hNdef
  set E : ℝ := 8 * Real.exp (363 * Kf) with hEdef
  set τr : ℝ := Sub44Propagation.tau44 τ₁ E r with hτdef
  have hKfpos : 0 < Kf := by rw [hKfdef]; exact_mod_cast (show 0 < kf by omega)
  have h1024 : (1024 : ℝ) ≤ Kf := by linarith [hk10]
  have hNpos : 0 < NR := by rw [hNdef]; exact_mod_cast NeZero.pos N
  have hspos : 0 < sR := by rw [hsdef]; exact_mod_cast hSpos
  have hEpos : 0 < E := by rw [hEdef]; positivity
  have h2Epos : 0 < 2 * E := by linarith
  have hτpos : 0 < τr := lt_of_lt_of_le (div_pos hspos (pow_pos h2Epos r)) hτge
  have hlogα : -(363 * Kf) ≤ Real.log (sR / NR) := by
    have h := Real.log_le_log (Real.exp_pos _) hαge
    rwa [Real.log_exp] at h
  have hlogdiv : Real.log (sR / NR) = Real.log sR - Real.log NR :=
    Real.log_div hspos.ne' hNpos.ne'
  have hlogs : Real.log NR - 363 * Kf ≤ Real.log sR := by linarith [hlogα, hlogdiv]
  have hlogτ : Real.log sR - (r : ℝ) * Real.log (2 * E) ≤ Real.log τr := by
    have h := Real.log_le_log (div_pos hspos (pow_pos h2Epos r)) hτge
    rwa [Real.log_div hspos.ne' (pow_pos h2Epos r).ne', Real.log_pow] at h
  have hlog16 : Real.log 16 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h1 3
    have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3] at h2
    norm_num at h2
    linarith [h2]
  have hlog2E : Real.log (2 * E) = Real.log 16 + 363 * Kf := by
    have heq : (2 : ℝ) * E = 16 * Real.exp (363 * Kf) := by
      rw [hEdef]; ring
    rw [heq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hlog2Ege : 0 ≤ Real.log (2 * E) := by
    rw [hlog2E]
    have h16nn : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    linarith [h16nn, hKfpos.le]
  have hrR : (r : ℝ) ≤ Kf := by rw [hKfdef]; exact_mod_cast hr
  have hmul : (r : ℝ) * Real.log (2 * E) ≤ Kf * (3 + 363 * Kf) := by
    refine le_trans (mul_le_mul_of_nonneg_right hrR hlog2Ege) ?_
    apply mul_le_mul_of_nonneg_left _ hKfpos.le
    linarith [hlog2E, hlog16]
  have h11 : (3000 : ℝ) ≤ Kf ^ 11 := by
    have h1 : ((2 : ℝ) ^ 10) ^ 11 ≤ Kf ^ 11 := pow_le_pow_left₀ (by norm_num) hk10 11
    have h2 : ((2 : ℝ) ^ 10) ^ 11 = (2 : ℝ) ^ 110 := by rw [← pow_mul]
    have h3 : (3000 : ℝ) ≤ (2 : ℝ) ^ 110 := by
      refine le_trans (by norm_num : (3000 : ℝ) ≤ (2 : ℝ) ^ 12) ?_
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith [h1, h2, h3]
  have h13 : (3000 : ℝ) * Kf ^ 2 ≤ Kf ^ 13 := by
    have heq : Kf ^ 13 = Kf ^ 11 * Kf ^ 2 := by rw [← pow_add]
    rw [heq]
    exact mul_le_mul_of_nonneg_right h11 (pow_nonneg hKfpos.le 2)
  have hlogNnn : 0 ≤ Real.log NR := by
    apply Real.log_nonneg
    rw [hNdef]
    exact_mod_cast NeZero.pos N
  have hgoal_log : Real.log (16 * NR ^ 2) ≤ Real.log (sR * τr ^ 2) := by
    rw [Real.log_mul (by norm_num) (pow_pos hNpos 2).ne', Real.log_pow,
      Real.log_mul hspos.ne' (pow_pos hτpos 2).ne', Real.log_pow]
    push_cast
    nlinarith [hlog16, hlogN, hlogs, hlogτ, hmul, h13, h1024, hlogNnn,
      mul_le_mul_of_nonneg_left h1024 hKfpos.le]
  calc 16 * NR ^ 2 = Real.exp (Real.log (16 * NR ^ 2)) :=
        (Real.exp_log (mul_pos (by norm_num) (pow_pos hNpos 2))).symm
    _ ≤ Real.exp (Real.log (sR * τr ^ 2)) := Real.exp_le_exp.mpr hgoal_log
    _ = sR * τr ^ 2 := Real.exp_log (mul_pos hspos (pow_pos hτpos 2))

/-- **Produced-scale numeric** `16N² ≤ |S|·τ(r)²` at levels `1 ≤ r < kf`,
modulo the flagged `InitFirstOrWeak196` (for `τ₁ ≥ |S|/(2K)` via Sub215
`tau1Canon_ge_of_produced215`). -/
theorem sixteen_mul_sq_le_at_produced217 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hFW : Sub196InitCases.InitFirstOrWeak196)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r < kf) :
    16 * (N : ℝ) ^ 2
      ≤ ((X''.image f).card : ℝ)
        * (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) r) ^ 2 := by
  classical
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
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hτge : ((X''.image f).card : ℝ)
        / ((2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ r)
      ≤ Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) r := by
    obtain ⟨s', rfl⟩ : ∃ s', r = s' + 1 := ⟨r - 1, by omega⟩
    have hτ1ge := tau1Canon_ge_of_produced215 hFW hprod hkpos
    have h2Kpos : (0 : ℝ) < 2 * (8 * Real.exp (363 * (kf : ℝ))) := by positivity
    have heq1 : ((X''.image f).card : ℝ)
          / ((2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s' + 1))
        = (((X''.image f).card : ℝ) / (2 * (8 * Real.exp (363 * (kf : ℝ)))))
          / ((2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ s') := by
      rw [pow_succ', div_div]
    have heq2 : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) (s' + 1)
        = Sub57FinalAssembly.tau1Canon (X''.image f)
          / ((2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ s') := rfl
    rw [heq1, heq2]
    exact (div_le_div_iff_of_pos_right (pow_pos h2Kpos s')).mpr hτ1ge
  have hk10 : (2 : ℝ) ^ 10 ≤ (kf : ℝ) :=
    le_trans (pow_le_pow_right₀ (by norm_num) (show 10 ≤ 88 by norm_num)) hk88
  exact sixteen_mul_sq_le_s_mul_tau_sq217 hk10 hk2 hrk.le
    (log_N_ge_kf13_of_produced217 hprod) (exp_neg_le_alpha_of_produced217 hprod)
    hSpos hτge

/-- At a produced tuple the crude L² numeric fails at every level `1 ≤ r`
(§4 applied with `τ₁ = tau1Canon S ≤ |S|`, `1 ≤ 2K`). -/
theorem not_crudeNumeric_at_produced217 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ∀ r : ℕ, 1 ≤ r →
      ¬ (16 * (N : ℝ) ^ 2 * ((X''.image f).card : ℝ) ^ (r + 1)
        ≤ (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) r) ^ 3
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)) := by
  classical
  have hkpos : 0 < kf := by
    have hk2 := (hk88_of_threshold215 hprod.1).2
    omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have h2K : (1 : ℝ) ≤ 2 * (8 * Real.exp (363 * (kf : ℝ))) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp (by positivity)
    linarith [hexp1]
  exact not_crudeNumeric217_of_tau1Canon (X''.image f) hSpos hKpos h2K
    Sub57FinalAssembly.tau1Canon_le_card

/-- **Assembly (conditional on the model spread bound)**: at a produced
tuple, `ModelSq217` + `InitFirstOrWeak196` (for the numeric
`16N² ≤ |S|τ(r)²`) give `TailGain217` at levels `1 ≤ r < kf`. -/
theorem tailGain217_of_modelSq217_at_produced {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hFW : Sub196InitCases.InitFirstOrWeak196)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (D : Finset (AddChar (ZMod N) ℂ))
    (hModel : ∀ r : ℕ, 1 ≤ r → r < kf →
      (∑ ψ ∈ outSet216 D,
          (specB215 (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) r ψ) ^ 2)
        ≤ ((goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ) ^ 2 / (N : ℝ) ^ 3) :
    TailGain217 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) D := by
  classical
  have hkpos : 0 < kf := by
    have hk2 := (hk88_of_threshold215 hprod.1).2
    omega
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
  intro r hr1 hrk
  exact tailCS_le_of_modelSq217_level hτpos hKpos r D (hModel r hr1 hrk)
    (sixteen_mul_sq_le_at_produced217 hFW hprod hr1 hrk)

end Erdos787Analytic.Sub217TailGain

#print axioms Erdos787Analytic.Sub217TailGain.norm_fourierCoeff_ind215_le217
#print axioms Erdos787Analytic.Sub217TailGain.sum_sq_card_extSet_le217
#print axioms Erdos787Analytic.Sub217TailGain.sum_norm_sq_fourier_ext_le217
#print axioms Erdos787Analytic.Sub217TailGain.specB_le_crude217
#print axioms Erdos787Analytic.Sub217TailGain.sum_sq_out_specB_le217
#print axioms Erdos787Analytic.Sub217TailGain.sum_out_specB_le_crude_mul_N217
#print axioms Erdos787Analytic.Sub217TailGain.tailCS_le_of_sumSqB217_level
#print axioms Erdos787Analytic.Sub217TailGain.tailGain216_of_sumSqB217
#print axioms Erdos787Analytic.Sub217TailGain.tailGain217_of_sumSqB217
#print axioms Erdos787Analytic.Sub217TailGain.tailCS_le_of_modelSq217_level
#print axioms Erdos787Analytic.Sub217TailGain.sumSqB217_of_crudeNumeric217
#print axioms Erdos787Analytic.Sub217TailGain.not_crude_numeric217
#print axioms Erdos787Analytic.Sub217TailGain.not_crude_numeric_triangle217
#print axioms Erdos787Analytic.Sub217TailGain.not_crudeNumeric217_of_tau1Canon
#print axioms Erdos787Analytic.Sub217TailGain.tailTri216_le_crude217
#print axioms Erdos787Analytic.Sub217TailGain.tailTri216_le_quarter_of_crude217
#print axioms Erdos787Analytic.Sub217TailGain.log_N_ge_kf13_of_produced217
#print axioms Erdos787Analytic.Sub217TailGain.exp_neg_le_alpha_of_produced217
#print axioms Erdos787Analytic.Sub217TailGain.sixteen_mul_sq_le_s_mul_tau_sq217
#print axioms Erdos787Analytic.Sub217TailGain.sixteen_mul_sq_le_at_produced217
#print axioms Erdos787Analytic.Sub217TailGain.not_crudeNumeric_at_produced217
#print axioms Erdos787Analytic.Sub217TailGain.tailGain217_of_modelSq217_at_produced
