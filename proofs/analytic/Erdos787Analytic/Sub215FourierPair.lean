import Erdos787Analytic.Sub214OffDiag
import Erdos787Analytic.BernsteinChang

/-!
# Sub215: Fourier-analytic attempt at `OffDiagPair214` (produced tuples)

Scratch only: `C:\Temp\opencode\sub215_fourierpair.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub215_fourierpair.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verdict (summary; details in section headers below)

* **Proved (§1–§2):** the exact Fourier expansion of the pair count
  `pair_S(T) = #{(a,b)∈T² : a+b∈2S}` in the in-tree normalization
  (`fourierCoeff f ψ = (card G)⁻¹ ∑ x, f x * conj(ψ x)`, `FiniteFourier`),
  its averaged form over `good_r` with main term `α|E_y|`
  (`α=|S|/N`), the absolute-error bound, and the Cauchy–Schwarz bound over
  characters in terms of the explicit spectrum quantity
  `B_{r,ψ} = ∑_{y∈good_r} |Ê_y(ψ)|²/|E_y|`.
* **Proved (§3):** the signed large-spectrum split: tail outside a main
  spectrum set `M` is `≤ N·U·#good_r` from `∑_ψ B_{r,ψ} = #good_r/N`
  (Parseval per fibre) and a max-coefficient bound `U` outside `M`;
  Chang's theorem (in-tree `BernsteinChang`) gives such an `M` (the
  doubled large spectrum of `S` at threshold `1/2`) with `U ≤ α/2` and
  dissociated generating set of cardinality `≤ 8 log(N/|S|)`.
* **Not proved, and the naive versions are false (§4, numerics):**
  the absolute-error / max-coefficient / CS-over-characters inputs are
  *insufficient* for interval-like `S`: numerically
  `Err_abs/main ≈ 1/α` (e.g. `20.7` at `α≈0.05`, `214` at `α≈0.005`),
  so per-fibre and CS-averaged triangle bounds exceed the main term by
  `≈1/α` at every scale, while the needed margin is only that the error
  be `< main - target ≈ main`. The signed error is in fact large
  *positive* for intervals (the large-spectrum terms align), so the exact
  remaining input is the signed main-over-`M` lower bound `hMain215`
  (§3), stated verbatim below. It is **not** derived here from
  `hp1_prod209`/`InitFirstOrWeak196`/doubling; §4 explains why the
  fibre-wise `hp1` (MidAvg44 for `E_y`) route is false for `r≥2`
  (random fibres in an interval: `midRep(E_y) ≈ α_{E_y}|E_y|² ≪ |E_y|²/K`)
  and why the budget in `hp1_prime209minus2` does not absorb the fibre
  density at level `r`.
* **Conditional conclusions (§2–§3):** `AvgPair214` at every level
  `1≤r<kf` (hence `OffDiagPair214` by Sub214's iff, level `0` free for
  `τ₁=tau1Canon S`) follows from the explicitly stated spectrum inputs.
  At produced tuples `τ₁=tau1Canon S`, `K=8exp(363kf)`:
  `τ₁≥|S|/(2K)` modulo the flagged `InitFirstOrWeak196` (Sub209/Sub214),
  density `α≥1/(17(Dd kf)^4)` (derived in §5 from `ProducedTuple209`),
  and `αK>1` (derived in §5 from Sub209's budget lemma).

Numerics: `C:\Temp\opencode\sub215_numeric.py` (FFT-based brute force,
`K=20`): intervals/AP/two-intervals/subgroup/random, `r≤3`.
`AvgPair` ratios `≥10` at `r=1` growing like `(2K)^r` (statement true
with margin), while `Err_abs/main₀≈1/α` and the CS bound `≈22×main₀`
at `α≈0.05` (both absolute routes false as sufficient conditions).
Split numerics (`sub215_numeric2.py`, `M={ψ:|μ̂_S(2ψ)|≥1/2}`):
for interval500/`N=10007` (`α≈0.05`, `r=1`): `main0+mainM-tail_bound_NU
=6806 ≥ target 3125`, but for interval50/`N=10007` (`α≈0.005`) it is
`-106 < 31`: the `N·U·#good` tail bound is borderline and loses exactly
the `Σ_{ψ∉M}B_ψ ≪ #good/N` gain; no unconditional signed bound is claimed.
-/

open Erdos787Analytic
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub215FourierPair

set_option maxRecDepth 8192

/-! ## §1. Pair count of a general set `T` relative to `S`, and its Fourier expansion -/

/-- Indicator function of a finset in `ZMod N`, as a complex function.
(Not in-tree `ind40`, which is for prime moduli in `MidpointCount`.) -/
noncomputable def ind215 {N : ℕ} [NeZero N] (T : Finset (ZMod N)) : ZMod N → ℂ :=
  fun x => if x ∈ T then 1 else 0

/-- Pair count relative to `S`: `pair_S(T) = #{(a,b)∈T² : a+b∈2S}`.
For `T = extSet38 S r y` this is `pairEnergy38 S r y` (proved below). -/
def pairRel215 {N : ℕ} [NeZero N] (S T : Finset (ZMod N)) : ℕ :=
  ((T ×ˢ T).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card

theorem pairRel215_eq_pairEnergy38 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (y : Fin r → ZMod N) :
    pairRel215 S (Sub38ExtensionEnergy.extSet38 S r y)
      = Sub38ExtensionEnergy.pairEnergy38 S r y := by
  classical
  unfold pairRel215 Sub38ExtensionEnergy.pairEnergy38
  congr 1
  apply Finset.filter_congr
  intro p _
  simp only [Sub38ExtensionEnergy.twoS38, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, hz2⟩
    exact ⟨z, hz, hz2.symm⟩
  · rintro ⟨z, hz, hz2⟩
    exact ⟨z, hz, hz2.symm⟩

theorem ind215_apply {N : ℕ} [NeZero N] (T : Finset (ZMod N)) (x : ZMod N) :
    ind215 T x = if x ∈ T then 1 else 0 := rfl

/-- `conj (ind215 T x) = ind215 T x` (values `0,1`). -/
theorem conj_ind215 {N : ℕ} [NeZero N] (T : Finset (ZMod N)) (x : ZMod N) :
    (starRingEnd ℂ) (ind215 T x) = ind215 T x := by
  by_cases hx : x ∈ T <;> simp [ind215, hx]

/-- Zero-frequency coefficient of an indicator: `|T|/N`. -/
theorem fourierCoeff_ind215_zero {N : ℕ} [NeZero N] (T : Finset (ZMod N)) :
    fourierCoeff (ind215 T) 0 = (T.card : ℂ) / (N : ℂ) := by
  classical
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold fourierCoeff ind215
  simp only [AddChar.coe_zero, Pi.one_apply, map_one, mul_one]
  rw [ZMod.card N]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp [div_eq_inv_mul]

/-- Character sum over `T` in terms of the Fourier coefficient:
`∑_{a∈T} ψ a = N · conj(Ê_T(ψ))`. -/
theorem sum_mem_char_eq {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    (∑ a ∈ T, ψ a) = (N : ℂ) * (starRingEnd ℂ) (fourierCoeff (ind215 T) ψ) := by
  classical
  have hconj := conj_fourierCoeff (ind215 T) ψ
  rw [ZMod.card N] at hconj
  rw [Finset.sum_congr rfl (fun x _ => by rw [conj_ind215])] at hconj
  have hsum2 : (∑ x : ZMod N, ind215 T x * ψ x) = ∑ a ∈ T, ψ a := by
    have hterm : ∀ x : ZMod N, ind215 T x * ψ x = if x ∈ T then ψ x else 0 := by
      intro x
      by_cases hx : x ∈ T <;> simp [ind215, hx]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [hsum2] at hconj
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [hconj]
  field_simp

/-- Doubling pullback of coefficients, for odd `N`:
`Ê_{2S}(ψ) = Ê_S(ψ+ψ)`. Uses injectivity of `z↦z+z` on `ZMod N`. -/
theorem fourierCoeff_twoS38 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) ψ
      = fourierCoeff (ind215 S) (ψ + ψ) := by
  classical
  have hinj : Function.Injective (fun z : ZMod N => z + z) :=
    fun x y h => injective_add_self_of_odd hNodd h
  unfold fourierCoeff
  rw [ZMod.card N]
  congr 1
  have h1 : (∑ x : ZMod N, ind215 (Sub38ExtensionEnergy.twoS38 S) x
        * (starRingEnd ℂ) (ψ x))
      = ∑ z ∈ S, (starRingEnd ℂ) (ψ (z + z)) := by
    have hterm : ∀ x : ZMod N, ind215 (Sub38ExtensionEnergy.twoS38 S) x
        * (starRingEnd ℂ) (ψ x)
        = if x ∈ Sub38ExtensionEnergy.twoS38 S then (starRingEnd ℂ) (ψ x) else 0 := by
      intro x
      by_cases hx : x ∈ Sub38ExtensionEnergy.twoS38 S <;> simp [ind215, hx]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite_mem,
      Finset.univ_inter, Sub38ExtensionEnergy.twoS38,
      Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
  have h2 : (∑ x : ZMod N, ind215 S x * (starRingEnd ℂ) ((ψ + ψ) x))
      = ∑ z ∈ S, (starRingEnd ℂ) (ψ (z + z)) := by
    have hterm : ∀ x : ZMod N, ind215 S x * (starRingEnd ℂ) ((ψ + ψ) x)
        = if x ∈ S then (starRingEnd ℂ) (ψ (x + x)) else 0 := by
      intro x
      have hpp : (ψ + ψ) x = ψ (x + x) := by
        rw [AddChar.add_apply, AddChar.map_add_eq_mul]
      by_cases hx : x ∈ S <;> simp [ind215, hx, hpp]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [h1, h2]

/-- **Fourier expansion of the pair count** (odd `N`):
`(pair_S(T) : ℂ) = N² ∑_ψ Ŝ(ψ+ψ) · conj(T̂(ψ))²`. -/
theorem pairRel215_fourier {N : ℕ} [NeZero N] (hNodd : Odd N) (S T : Finset (ZMod N)) :
    ((pairRel215 S T : ℕ) : ℂ)
      = (N : ℂ) ^ 2 * ∑ ψ : AddChar (ZMod N) ℂ,
          fourierCoeff (ind215 S) (ψ + ψ)
            * ((starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)) ^ 2 := by
  classical
  have hcast : ((pairRel215 S T : ℕ) : ℂ)
      = ∑ a ∈ T, ∑ b ∈ T, ind215 (Sub38ExtensionEnergy.twoS38 S) (a + b) := by
    have hnat : (((T ×ˢ T).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℂ)
        = ∑ p ∈ T ×ˢ T,
            (if p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℂ) else 0) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    unfold pairRel215
    rw [hnat, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rfl
  have hexp : ∀ a ∈ T, ∀ b ∈ T,
      ind215 (Sub38ExtensionEnergy.twoS38 S) (a + b)
        = ∑ ψ : AddChar (ZMod N) ℂ,
            fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) ψ * ψ (a + b) :=
    fun a _ b _ => fourier_inversion _ _
  have hswap : (∑ a ∈ T, ∑ b ∈ T, ∑ ψ : AddChar (ZMod N) ℂ,
        fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) ψ * ψ (a + b))
      = ∑ ψ : AddChar (ZMod N) ℂ,
          fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) ψ
            * ((∑ a ∈ T, ψ a) * (∑ b ∈ T, ψ b)) := by
    have hterm : ∀ a ∈ T, ∀ b ∈ T,
        (∑ ψ : AddChar (ZMod N) ℂ,
          fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) ψ * ψ (a + b))
        = ∑ ψ : AddChar (ZMod N) ℂ,
            fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) ψ * (ψ a * ψ b) := by
      intro a _ b _
      apply Finset.sum_congr rfl
      intro ψ _
      rw [AddChar.map_add_eq_mul]
    calc (∑ a ∈ T, ∑ b ∈ T, ∑ ψ : AddChar (ZMod N) ℂ,
            fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) ψ * ψ (a + b))
        = ∑ a ∈ T, ∑ b ∈ T, ∑ ψ : AddChar (ZMod N) ℂ,
            fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) ψ * (ψ a * ψ b) :=
          Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hterm a ha b hb))
      _ = ∑ a ∈ T, ∑ ψ : AddChar (ZMod N) ℂ, ∑ b ∈ T,
            fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) ψ * (ψ a * ψ b) := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
      _ = ∑ ψ : AddChar (ZMod N) ℂ, ∑ a ∈ T, ∑ b ∈ T,
            fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) ψ * (ψ a * ψ b) := by
          rw [Finset.sum_comm]
      _ = ∑ ψ : AddChar (ZMod N) ℂ,
            fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) ψ
              * ((∑ a ∈ T, ψ a) * (∑ b ∈ T, ψ b)) := by
          apply Finset.sum_congr rfl
          intro ψ _
          rw [Finset.sum_mul_sum]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
  rw [hcast, Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hexp a ha b hb)),
    hswap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [fourierCoeff_twoS38 hNodd S ψ, sum_mem_char_eq T ψ]
  ring

/-- Signed Fourier error of the pair count (all nonzero characters). -/
noncomputable def err215 {N : ℕ} [NeZero N] (S T : Finset (ZMod N)) : ℂ :=
  (N : ℂ) ^ 2 * ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
    fourierCoeff (ind215 S) (ψ + ψ)
      * ((starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)) ^ 2

/-- **Main term + signed error**: `pair_S(T) = α|T|² + Re(err)`, `α=|S|/N`. -/
theorem pairRel215_eq_main_add_err {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) :
    ((pairRel215 S T : ℕ) : ℂ)
      = ((((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ) ^ 2 : ℝ) : ℂ) + err215 S T := by
  classical
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set F : AddChar (ZMod N) ℂ → ℂ := fun ψ =>
    fourierCoeff (ind215 S) (ψ + ψ)
      * ((starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)) ^ 2 with hFdef
  have hfilter : Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)
      = Finset.univ.erase 0 := by
    ext ψ
    simp
  have hsplit : (∑ ψ : AddChar (ZMod N) ℂ, F ψ)
      = F 0 + ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0), F ψ := by
    rw [hfilter]
    exact (Finset.add_sum_erase Finset.univ F (Finset.mem_univ 0)).symm
  have hmain0 : (N : ℂ) ^ 2 * F 0
      = ((((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ) ^ 2 : ℝ) : ℂ) := by
    have h0 : F 0 = ((S.card : ℂ) / (N : ℂ)) * (((T.card : ℂ) / (N : ℂ))) ^ 2 := by
      rw [hFdef]
      simp only [add_zero]
      rw [fourierCoeff_ind215_zero, fourierCoeff_ind215_zero]
      simp
    rw [h0]
    have hcast : ((((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ) ^ 2 : ℝ) : ℂ)
        = ((S.card : ℂ) / (N : ℂ)) * ((T.card : ℂ)) ^ 2 := by
      push_cast
      ring
    rw [hcast]
    field_simp
  rw [pairRel215_fourier hNodd S T]
  have hsum : (∑ ψ : AddChar (ZMod N) ℂ,
        fourierCoeff (ind215 S) (ψ + ψ)
          * ((starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)) ^ 2)
      = ∑ ψ : AddChar (ZMod N) ℂ, F ψ := rfl
  rw [hsum, hsplit]
  unfold err215
  rw [mul_add, hmain0]

/-- Real form: `(pair_S(T) : ℝ) = α|T|² + (err215 S T).re`. -/
theorem pairRel215_real {N : ℕ} [NeZero N] (hNodd : Odd N) (S T : Finset (ZMod N)) :
    (pairRel215 S T : ℝ)
      = ((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ) ^ 2 + (err215 S T).re := by
  have h := pairRel215_eq_main_add_err hNodd S T
  have hre := congrArg Complex.re h
  simpa only [Complex.natCast_re, Complex.add_re, Complex.ofReal_re] using hre

/-! ## §2. Parseval, character doubling, averaged identity, CS bound, reduction -/

/-- Parseval for an indicator on `ZMod N`: `∑_ψ |Ê_T(ψ)|² = |T|/N`. -/
theorem sum_norm_sq_coeff_ind215 {N : ℕ} [NeZero N] (T : Finset (ZMod N)) :
    (∑ ψ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 T) ψ‖ ^ 2)
      = (T.card : ℝ) / (N : ℝ) := by
  classical
  have h := fourier_parseval (ind215 T)
  have hsumx : (∑ x : ZMod N, ‖ind215 T x‖ ^ 2) = (T.card : ℝ) := by
    have hterm : ∀ x : ZMod N, ‖ind215 T x‖ ^ 2 = if x ∈ T then (1 : ℝ) else 0 := by
      intro x
      by_cases hx : x ∈ T <;> simp [ind215, hx]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite_mem, Finset.univ_inter]
    simp
  rw [ZMod.card N] at h
  rw [h, hsumx]
  rw [div_eq_inv_mul, mul_comm]

/-- Doubling `ψ↦ψ+ψ` is injective on characters of `ZMod N` for odd `N`
(the dual group has odd order). -/
theorem addChar_add_self_injective215 {N : ℕ} [NeZero N] (hNodd : Odd N) :
    Function.Injective (fun ψ : AddChar (ZMod N) ℂ => ψ + ψ) := by
  intro ψ φ h
  set θ : AddChar (ZMod N) ℂ := ψ - φ with hθdef
  have hθ : θ + θ = 0 := by
    have heq : (ψ - φ) + (ψ - φ) = (ψ + ψ) - (φ + φ) := by abel
    have h' : ψ + ψ = φ + φ := h
    rw [hθdef, heq, h']
    simp
  have hdvd2 : addOrderOf θ ∣ 2 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [two_nsmul]; exact hθ)
  have hdvdN : addOrderOf θ ∣ N := by
    have hcard : addOrderOf θ ∣ Fintype.card (AddChar (ZMod N) ℂ) :=
      addOrderOf_dvd_card
    rwa [AddChar.card_eq, ZMod.card N] at hcard
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
  · have hθ0 : θ = 0 := AddMonoid.addOrderOf_eq_one_iff.mp h1
    have : ψ - φ = 0 := hθ0
    exact sub_eq_zero.mp this
  · exfalso
    rw [h2] at hdvdN
    obtain ⟨c, hc⟩ := hdvdN
    obtain ⟨k, hk⟩ := hNodd
    omega

/-- `∑_{ψ≠0} |Ŝ(ψ+ψ)|² ≤ |S|/N` (doubling permutes the dual group). -/
theorem sum_norm_sq_coeff_add_self_le {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) :
    (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
        ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
      ≤ (S.card : ℝ) / (N : ℝ) := by
  classical
  have hbij : Function.Bijective (fun ψ : AddChar (ZMod N) ℂ => ψ + ψ) :=
    (addChar_add_self_injective215 hNodd).bijective_of_finite
  have hsum_eq : (∑ ψ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
      = ∑ φ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 S) φ‖ ^ 2 := by
    let e : AddChar (ZMod N) ℂ ≃ AddChar (ZMod N) ℂ :=
      Equiv.ofBijective _ hbij
    have := Equiv.sum_comp e (fun φ : AddChar (ZMod N) ℂ =>
      ‖fourierCoeff (ind215 S) φ‖ ^ 2)
    simpa [e] using this
  calc (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
          ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
      ≤ ∑ ψ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ψ _ _ => sq_nonneg _)
    _ = (S.card : ℝ) / (N : ℝ) := by rw [hsum_eq, sum_norm_sq_coeff_ind215]

/-- Spectrum weight of level `r` at character `ψ`:
`B_{r,ψ} = ∑_{y∈good_r} |Ê_y(ψ)|²/|E_y|`. -/
noncomputable def specB215 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) (ψ : AddChar (ZMod N) ℂ) : ℝ :=
  ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
    ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
      / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)

theorem specB215_nonneg {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) (ψ : AddChar (ZMod N) ℂ) : 0 ≤ specB215 S τ₁ K r ψ := by
  apply Finset.sum_nonneg
  intro y _
  exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Averaged signed Fourier error over `good_r`. -/
noncomputable def errSum215 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) : ℂ :=
  ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
    (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
      * err215 S (Sub38ExtensionEnergy.extSet38 S r y)

/-- **Averaged identity**: `∑_{good_r} pair_y/|E_y|
= ∑_{good_r} α|E_y| + Re(errSum_r)`. No positivity of `τ₁,K` needed. -/
theorem sum_pair_div_eq_main_add_err215 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ) :
    (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      = (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
        + (errSum215 S τ₁ K r).re := by
  classical
  have hper : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = ((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          + (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
              * (err215 S (Sub38ExtensionEnergy.extSet38 S r y)).re := by
    intro y _
    have hreal := pairRel215_real hNodd S (Sub38ExtensionEnergy.extSet38 S r y)
    rw [pairRel215_eq_pairEnergy38] at hreal
    by_cases he : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) = 0
    · rw [he]
      simp at hreal ⊢
    · have hne : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≠ 0 := he
      rw [hreal]
      field_simp
  have hre : (errSum215 S τ₁ K r).re
      = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
            * (err215 S (Sub38ExtensionEnergy.extSet38 S r y)).re := by
    unfold errSum215
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp
  rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, ← hre]

/-- Per-set absolute error bound: `|err_S(T)| ≤ N²∑_{ψ≠0}|Ŝ(ψ+ψ)|·|T̂(ψ)|²`. -/
theorem norm_err215_le {N : ℕ} [NeZero N] (S T : Finset (ZMod N)) :
    ‖err215 S T‖ ≤ (N : ℝ) ^ 2
      * ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
          ‖fourierCoeff (ind215 S) (ψ + ψ)‖
            * ‖fourierCoeff (ind215 T) ψ‖ ^ 2 := by
  classical
  unfold err215
  have hnormN : ‖(N : ℂ) ^ 2‖ = (N : ℝ) ^ 2 := by
    simp
  rw [norm_mul, hnormN]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun ψ _ => ?_))
  simp [norm_pow]

/-- Averaged absolute error bound in terms of `specB215`. -/
theorem norm_errSum215_le {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) :
    ‖errSum215 S τ₁ K r‖ ≤ (N : ℝ) ^ 2
      * ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
          ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ := by
  classical
  have hstep1 : ‖errSum215 S τ₁ K r‖
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
            * ((N : ℝ) ^ 2
              * ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
                  ‖fourierCoeff (ind215 S) (ψ + ψ)‖
                    * ‖fourierCoeff
                        (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2) := by
    unfold errSum215
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun y _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_err215_le S _)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine le_trans hstep1 (le_of_eq ?_)
  unfold specB215
  rw [Finset.mul_sum]
  calc (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
            * ((N : ℝ) ^ 2
              * ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
                  ‖fourierCoeff (ind215 S) (ψ + ψ)‖
                    * ‖fourierCoeff
                        (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2))
      = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
            (N : ℝ) ^ 2 * (‖fourierCoeff (ind215 S) (ψ + ψ)‖
              * (‖fourierCoeff
                    (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
                  / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) := by
        apply Finset.sum_congr rfl
        intro y _
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ψ _
        ring
    _ = ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
          ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            (N : ℝ) ^ 2 * (‖fourierCoeff (ind215 S) (ψ + ψ)‖
              * (‖fourierCoeff
                    (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
                  / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) :=
        Finset.sum_comm
    _ = ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
          (N : ℝ) ^ 2 * (‖fourierCoeff (ind215 S) (ψ + ψ)‖
            * ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                ‖fourierCoeff
                    (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
                  / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := by
        apply Finset.sum_congr rfl
        intro ψ _
        simp_rw [Finset.mul_sum]

/-- Cauchy–Schwarz over characters: absolute bound `≤ N²√α · (∑_{ψ≠0}B_ψ²)^{1/2}`. -/
theorem norm_errSum215_le_cs {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) :
    ‖errSum215 S τ₁ K r‖ ≤ (N : ℝ) ^ 2
      * Real.sqrt ((S.card : ℝ) / (N : ℝ))
      * Real.sqrt (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
          (specB215 S τ₁ K r ψ) ^ 2) := by
  classical
  set filt : Finset (AddChar (ZMod N) ℂ) :=
    Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0) with hfiltdef
  have hA_nonneg : 0 ≤ ∑ ψ ∈ filt, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 :=
    Finset.sum_nonneg (fun ψ _ => sq_nonneg _)
  have hB_nonneg : 0 ≤ ∑ ψ ∈ filt, (specB215 S τ₁ K r ψ) ^ 2 :=
    Finset.sum_nonneg (fun ψ _ => sq_nonneg _)
  have hsum_nonneg : 0 ≤ ∑ ψ ∈ filt,
      ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ :=
    Finset.sum_nonneg (fun ψ _ => mul_nonneg (norm_nonneg _)
      (specB215_nonneg S τ₁ K r ψ))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq filt
    (fun ψ => ‖fourierCoeff (ind215 S) (ψ + ψ)‖) (fun ψ => specB215 S τ₁ K r ψ)
  have hle_sqrt : (∑ ψ ∈ filt,
        ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ)
      ≤ Real.sqrt (∑ ψ ∈ filt, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
        * Real.sqrt (∑ ψ ∈ filt, (specB215 S τ₁ K r ψ) ^ 2) := by
    have h1 : (∑ ψ ∈ filt,
          ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ)
        = Real.sqrt ((∑ ψ ∈ filt,
            ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ) ^ 2) :=
      (Real.sqrt_sq hsum_nonneg).symm
    rw [h1]
    refine le_trans (Real.sqrt_le_sqrt hcs) (le_of_eq ?_)
    rw [Real.sqrt_mul hA_nonneg]
  have hsqrt_mono : Real.sqrt (∑ ψ ∈ filt, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
      ≤ Real.sqrt ((S.card : ℝ) / (N : ℝ)) :=
    Real.sqrt_le_sqrt (sum_norm_sq_coeff_add_self_le hNodd S)
  have hprod_le : Real.sqrt (∑ ψ ∈ filt, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
        * Real.sqrt (∑ ψ ∈ filt, (specB215 S τ₁ K r ψ) ^ 2)
      ≤ Real.sqrt ((S.card : ℝ) / (N : ℝ))
        * Real.sqrt (∑ ψ ∈ filt, (specB215 S τ₁ K r ψ) ^ 2) :=
    mul_le_mul_of_nonneg_right hsqrt_mono (Real.sqrt_nonneg _)
  refine le_trans (norm_errSum215_le S τ₁ K r) ?_
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  calc (N : ℝ) ^ 2 * ∑ ψ ∈ filt,
          ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ
      ≤ (N : ℝ) ^ 2 * (Real.sqrt (∑ ψ ∈ filt, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
          * Real.sqrt (∑ ψ ∈ filt, (specB215 S τ₁ K r ψ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hle_sqrt hN2
    _ ≤ (N : ℝ) ^ 2 * (Real.sqrt ((S.card : ℝ) / (N : ℝ))
          * Real.sqrt (∑ ψ ∈ filt, (specB215 S τ₁ K r ψ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod_le hN2
    _ = (N : ℝ) ^ 2 * Real.sqrt ((S.card : ℝ) / (N : ℝ))
          * Real.sqrt (∑ ψ ∈ filt, (specB215 S τ₁ K r ψ) ^ 2) := by ring

/-- **Reduction (CS form).** If the CS spectrum bound is at most
`α·τ(r)·#good_r − 2τ(r+1)·#good_r`, then `AvgPair214` holds at level `r`
(`1≤r`). This is the level-`r=1` statement with `τ(1)=τ₁`,
`2τ(2)=τ₁/K` as a special case. -/
theorem avgPair_level_of_cs215 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (_hSpos : 0 < S.card) (_hτ₁pos : 0 < τ₁) (_hK : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (hCS : (N : ℝ) ^ 2 * Real.sqrt ((S.card : ℝ) / (N : ℝ))
          * Real.sqrt (∑ ψ ∈ Finset.univ.filter
              (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0), (specB215 S τ₁ K r ψ) ^ 2)
        ≤ ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          - 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hmain_ge : ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have hconst : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r)
        = ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [← hconst]
    apply Finset.sum_le_sum
    intro y hy
    exact mul_le_mul_of_nonneg_left
      (Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy) hαnn
  have herr_ge : -((N : ℝ) ^ 2 * Real.sqrt ((S.card : ℝ) / (N : ℝ))
          * Real.sqrt (∑ ψ ∈ Finset.univ.filter
              (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0), (specB215 S τ₁ K r ψ) ^ 2))
      ≤ (errSum215 S τ₁ K r).re := by
    have habs := Complex.abs_re_le_norm (errSum215 S τ₁ K r)
    have hnorm := norm_errSum215_le_cs hNodd S τ₁ K r
    have h1 : -‖errSum215 S τ₁ K r‖ ≤ (errSum215 S τ₁ K r).re := by
      have h2 := neg_abs_le (errSum215 S τ₁ K r).re
      linarith [habs, h2]
    linarith [h1, hnorm]
  rw [sum_pair_div_eq_main_add_err215 hNodd S τ₁ K r]
  linarith [hmain_ge, herr_ge, hCS]

/-! ## §3. Signed large-spectrum split: tail bound and main-over-`M` input -/

/-- Fourier error contribution from a finset `Φ` of characters. -/
noncomputable def errPart215 {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (Φ : Finset (AddChar (ZMod N) ℂ)) : ℂ :=
  (N : ℂ) ^ 2 * ∑ ψ ∈ Φ,
    fourierCoeff (ind215 S) (ψ + ψ)
      * ((starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)) ^ 2

theorem err215_eq_errPart215 {N : ℕ} [NeZero N] (S T : Finset (ZMod N)) :
    err215 S T = errPart215 S T
      (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)) := rfl

/-- Averaged contribution from a finset `Φ` of characters. -/
noncomputable def errSumPart215 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) (Φ : Finset (AddChar (ZMod N) ℂ)) : ℂ :=
  ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
    (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
      * errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ

theorem err215_eq_main_add_tail215 {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (M : Finset (AddChar (ZMod N) ℂ)) (h0M : (0 : AddChar (ZMod N) ℂ) ∈ M) :
    err215 S T
      = errPart215 S T (M.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))
        + errPart215 S T (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ M)) := by
  classical
  have hunion : (M.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))
        ∪ (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ M))
      = Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0) := by
    ext ψ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨-, hne⟩ | hnot)
      · exact hne
      · intro hψ0
        apply hnot
        rw [hψ0]
        exact h0M
    · intro hne
      by_cases hψM : ψ ∈ M
      · exact Or.inl ⟨hψM, hne⟩
      · exact Or.inr hψM
  have hdisj : Disjoint (M.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))
      (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ M)) := by
    rw [Finset.disjoint_left]
    intro ψ hψ1 hψ2
    exact (Finset.mem_filter.mp hψ2).2 (Finset.mem_filter.mp hψ1).1
  unfold err215 errPart215
  rw [← mul_add, ← Finset.sum_union hdisj, hunion]

theorem errSum215_eq_main_add_tail215 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (M : Finset (AddChar (ZMod N) ℂ))
    (h0M : (0 : AddChar (ZMod N) ℂ) ∈ M) :
    errSum215 S τ₁ K r
      = errSumPart215 S τ₁ K r (M.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))
        + errSumPart215 S τ₁ K r
            (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ M)) := by
  classical
  unfold errSum215 errSumPart215
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [err215_eq_main_add_tail215 S _ M h0M, mul_add]

/-- Absolute bound for a partial error contribution. -/
theorem norm_errPart215_le {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (Φ : Finset (AddChar (ZMod N) ℂ)) :
    ‖errPart215 S T Φ‖ ≤ (N : ℝ) ^ 2
      * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
          * ‖fourierCoeff (ind215 T) ψ‖ ^ 2 := by
  classical
  unfold errPart215
  have hnormN : ‖(N : ℂ) ^ 2‖ = (N : ℝ) ^ 2 := by simp
  rw [norm_mul, hnormN]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun ψ _ => ?_))
  simp [norm_pow]

/-- **Tail bound outside a main spectrum set `M`.** If
`‖Ŝ(ψ+ψ)‖ ≤ U` for `ψ∉M`, the averaged tail is `≤ N·U·#good_r`.
Uses `∑_ψ B_{r,ψ} = #good_r/N` fibrewise via Parseval; the good fibres
must be nonempty (`hEpos`). -/
theorem norm_errSumPart_tail_le {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) (M : Finset (AddChar (ZMod N) ℂ)) {U : ℝ} (hU0 : 0 ≤ U)
    (hUbound : ∀ ψ ∉ M, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ≤ U)
    (hEpos : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≠ 0) :
    ‖errSumPart215 S τ₁ K r
        (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ M))‖
      ≤ (N : ℝ) * U
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  set Φ : Finset (AddChar (ZMod N) ℂ) :=
    Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ M) with hΦdef
  have hstep1 : ‖errSumPart215 S τ₁ K r Φ‖
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
            * ((N : ℝ) ^ 2 * U
              * ∑ ψ ∈ Φ, ‖fourierCoeff
                  (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2) := by
    unfold errSumPart215
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun y _ => ?_))
    have heinv_nn : (0 : ℝ)
        ≤ (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg heinv_nn]
    refine mul_le_mul_of_nonneg_left ?_ heinv_nn
    refine le_trans (norm_errPart215_le S _ Φ) ?_
    have hsum_le : (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
          * ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2)
        ≤ U * ∑ ψ ∈ Φ, ‖fourierCoeff
            (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ψ hψ
      have hψnot : ψ ∉ M := (Finset.mem_filter.mp hψ).2
      exact mul_le_mul_of_nonneg_right (hUbound ψ hψnot) (sq_nonneg _)
    calc (N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
            * ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
        ≤ (N : ℝ) ^ 2 * (U * ∑ ψ ∈ Φ, ‖fourierCoeff
              (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (N : ℝ) ^ 2 * U * ∑ ψ ∈ Φ, ‖fourierCoeff
              (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2 := by ring
  have hstep2 : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
            * ((N : ℝ) ^ 2 * U
              * ∑ ψ ∈ Φ, ‖fourierCoeff
                  (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2))
      ≤ ∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((N : ℝ) ^ 2 * U / (N : ℝ)) := by
    apply Finset.sum_le_sum
    intro y hy
    have he0 : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≠ 0 := hEpos y hy
    have he_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ 2 * U := by positivity
    have hsumΦ_le : (∑ ψ ∈ Φ, ‖fourierCoeff
            (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2)
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / (N : ℝ) := by
      rw [← sum_norm_sq_coeff_ind215]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun ψ _ _ => sq_nonneg _)
    have hfactor_nn : (0 : ℝ)
        ≤ (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ * ((N : ℝ) ^ 2 * U) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) he_nonneg
    calc (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
            * ((N : ℝ) ^ 2 * U
              * ∑ ψ ∈ Φ, ‖fourierCoeff
                  (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2)
        = ((((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ * ((N : ℝ) ^ 2 * U))
            * ∑ ψ ∈ Φ, ‖fourierCoeff
                (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2 := by ring
      _ ≤ ((((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ * ((N : ℝ) ^ 2 * U))
            * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsumΦ_le hfactor_nn
      _ = (N : ℝ) ^ 2 * U / (N : ℝ) := by
          field_simp
  refine le_trans hstep1 (le_trans hstep2 ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have heq : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        * ((N : ℝ) ^ 2 * U / (N : ℝ))
      = (N : ℝ) * U
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    field_simp
  rw [heq]

/-- **Reduction (signed split form).** Given a main spectrum set `M`
(`0∈M`, tail coefficients `≤U` outside `M`) and the signed main-term
input `hMain215 : -Cmain ≤ Re(mainErr_M)` verbatim below, plus the
numeric inequality, `AvgPair214` holds at level `r` (`1≤r`). -/
theorem avgPair_level_of_mainTail215 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K Cmain U : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (M : Finset (AddChar (ZMod N) ℂ)) (h0M : (0 : AddChar (ZMod N) ℂ) ∈ M)
    (hU0 : 0 ≤ U) (hUbound : ∀ ψ ∉ M, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ≤ U)
    (hMain : -Cmain ≤ (errSumPart215 S τ₁ K r
        (M.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re)
    (hNum : 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        ≤ ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          - Cmain - (N : ℝ) * U
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hEpos : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≠ 0 := by
    intro y hy
    have hpos : 0 < (Sub38ExtensionEnergy.extSet38 S r y).card :=
      Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44 hSpos hτ₁pos hK hy
    exact_mod_cast hpos.ne'
  have hmain_ge : ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have hconst : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r)
        = ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [← hconst]
    apply Finset.sum_le_sum
    intro y hy
    exact mul_le_mul_of_nonneg_left
      (Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy) hαnn
  have htail_norm := norm_errSumPart_tail_le S τ₁ K r M hU0 hUbound hEpos
  have herr_re : -Cmain - (N : ℝ) * U
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (errSum215 S τ₁ K r).re := by
    rw [errSum215_eq_main_add_tail215 S τ₁ K r M h0M, Complex.add_re]
    have htail_re : -((N : ℝ) * U
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
        ≤ (errSumPart215 S τ₁ K r
            (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ M))).re := by
      have habs := Complex.abs_re_le_norm (errSumPart215 S τ₁ K r
        (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ M)))
      have h2 := neg_abs_le (errSumPart215 S τ₁ K r
        (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ M))).re
      linarith [habs, h2, htail_norm]
    linarith [hMain, htail_re]
  rw [sum_pair_div_eq_main_add_err215 hNodd S τ₁ K r]
  linarith [hmain_ge, herr_re, hNum]

/-! ## §4. Chang large spectrum of `S` in `ZMod N` and the exact remaining input -/

/-- Indicator coefficients are `α` times density coefficients:
`Ê_S(ψ) = (|S|/N) · μ̂_S(ψ)`. -/
theorem fourierCoeff_ind215_eq_density {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    fourierCoeff (ind215 S) ψ
      = (((S.card : ℝ) / (N : ℝ)) : ℂ) * fourierCoeff (densityOfSubset S) ψ := by
  classical
  by_cases hSempty : S = ∅
  · subst hSempty
    simp [fourierCoeff, ind215, densityOfSubset]
  · have hScard : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hSempty)
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hS0 : (S.card : ℂ) ≠ 0 := by exact_mod_cast hScard
    have hfun : densityOfSubset S
        = fun x => ((N : ℂ) / (S.card : ℂ)) * ind215 S x := by
      funext x
      by_cases hx : x ∈ S <;> simp [densityOfSubset, ind215, hx, ZMod.card N]
    have hscal : ∀ (c : ℂ) (f : ZMod N → ℂ),
        fourierCoeff (fun x => c * f x) ψ = c * fourierCoeff f ψ := by
      intro c f
      unfold fourierCoeff
      have hterm : ∀ x : ZMod N, (c * f x) * (starRingEnd ℂ) (ψ x)
          = c * (f x * (starRingEnd ℂ) (ψ x)) := fun x => by ring
      rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum]
      ring
    have h1 : fourierCoeff (densityOfSubset S) ψ
        = ((N : ℂ) / (S.card : ℂ)) * fourierCoeff (ind215 S) ψ := by
      rw [hfun]
      exact hscal _ _
    have hα : (((S.card : ℝ) / (N : ℝ)) : ℂ) * ((N : ℂ) / (S.card : ℂ)) = 1 := by
      push_cast
      field_simp
    rw [h1, ← mul_assoc, hα, one_mul]

/-- Norm form: `‖Ê_S(ψ)‖ = α·‖μ̂_S(ψ)‖`. -/
theorem norm_fourierCoeff_ind215_eq {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    ‖fourierCoeff (ind215 S) ψ‖
      = ((S.card : ℝ) / (N : ℝ)) * ‖fourierCoeff (densityOfSubset S) ψ‖ := by
  rw [fourierCoeff_ind215_eq_density, norm_mul]
  congr 1
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  simp

/-- **Chang spectrum for `S` in `ZMod N`** (from in-tree `BernsteinChang`):
a dissociated `D` with `|D| ≤ 8 log(N/|S|)`, the `1/2`-large spectrum of
the density `μ_S` contained in `closure(D)`, and max indicator coefficient
`≤ α/2` outside `closure(D)`. -/
theorem exists_chang215 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSne : S.Nonempty) :
    ∃ D : Finset (AddChar (ZMod N) ℂ), DissociatedSet D
      ∧ (D.card : ℝ) ≤ 8 * Real.log ((N : ℝ) / (S.card : ℝ))
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 S) ψ‖ ≤ ((S.card : ℝ) / (N : ℝ)) / 2) := by
  classical
  obtain ⟨D, _hDsub, hDdis, hspan, hcard⟩ :=
    exists_dissociated_span_largeSpectrum_card_le hSne (η := (1 / 2 : ℝ)) (by norm_num)
  refine ⟨D, hDdis, ?_, ?_⟩
  · rw [ZMod.card N] at hcard
    have hcard' : (D.card : ℝ) * (1 / 4) ≤ 2 * Real.log ((N : ℝ) / (S.card : ℝ)) := by
      have := hcard
      norm_num at this ⊢
      linarith [this]
    linarith [hcard']
  · intro ψ hψ
    have hle : ‖fourierCoeff (densityOfSubset S) ψ‖ ≤ 1 / 2 := by
      by_contra hgt
      have hgt' : (1 / 2 : ℝ) < ‖fourierCoeff (densityOfSubset S) ψ‖ := not_le.mp hgt
      exact hψ (hspan ψ (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hgt'.le⟩))
    rw [norm_fourierCoeff_ind215_eq]
    have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc ((S.card : ℝ) / (N : ℝ)) * ‖fourierCoeff (densityOfSubset S) ψ‖
        ≤ ((S.card : ℝ) / (N : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hle hαnn
      _ = ((S.card : ℝ) / (N : ℝ)) / 2 := by ring

/-- Doubled Chang main set: `M_D = {ψ : ψ+ψ ∈ closure(D)}`. -/
noncomputable def mainSet215 {N : ℕ} [NeZero N] (D : Finset (AddChar (ZMod N) ℂ)) :
    Finset (AddChar (ZMod N) ℂ) :=
  Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ =>
    ψ + ψ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)))

theorem zero_mem_mainSet215 {N : ℕ} [NeZero N] (D : Finset (AddChar (ZMod N) ℂ)) :
    (0 : AddChar (ZMod N) ℂ) ∈ mainSet215 D := by
  simp [mainSet215]

/-- **Reduction with the Chang main set (exact remaining input).**
Assume the signed main-over-`M_D` bound
`hMain215 : -Cmain ≤ Re(errSumPart over M_D\{0})` verbatim, and the
numeric inequality with tail `N·(α/2)·#good = |S|·#good/2`.
Then `AvgPair214` holds at level `r` (`1≤r`). The tail bound and
`0∈M_D`, `U=α/2` outside `M_D` are proved here from Chang (§4);
`hMain215` is **not** proved (see header §4 numerics: absolute bounds
lose `1/α`; for random-like `S` at small scale `M_D={0}` and the signed
tail itself is the whole error). -/
theorem avgPair_level_of_changMain215 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K Cmain : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (D : Finset (AddChar (ZMod N) ℂ))
    (hDtail : ∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
      ‖fourierCoeff (ind215 S) ψ‖ ≤ ((S.card : ℝ) / (N : ℝ)) / 2)
    (hMain : -Cmain ≤ (errSumPart215 S τ₁ K r
        ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re)
    (hNum : 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        ≤ ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          - Cmain - (N : ℝ) * (((S.card : ℝ) / (N : ℝ)) / 2)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hαnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) / 2 :=
    div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  have hUbound : ∀ ψ ∉ mainSet215 D, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
      ≤ ((S.card : ℝ) / (N : ℝ)) / 2 := by
    intro ψ hψ
    have hnot : ψ + ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) := by
      intro hmem
      exact hψ (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hmem⟩)
    exact hDtail (ψ + ψ) hnot
  exact avgPair_level_of_mainTail215 hNodd hSpos hτ₁pos hK hr (mainSet215 D)
    (zero_mem_mainSet215 D) hαnn hUbound hMain hNum

/-! ## §5. Produced-tuple scale: density, `hk88`, `αK>1`, `τ₁`, assembly -/

/-- `2τ(r+1) = τ(r)/K` for `r≥1` (`tau44` with truncated exponent). -/
theorem two_mul_tau44_succ215 {τ₁ K : ℝ} (hK : 0 < K) {r : ℕ} (hr : 1 ≤ r) :
    2 * Sub44Propagation.tau44 τ₁ K (r + 1)
      = Sub44Propagation.tau44 τ₁ K r / K := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hd : (2 * K) ≠ 0 := ne_of_gt (mul_pos (by norm_num) hK)
  simp only [Sub44Propagation.tau44]
  rw [show s + 1 + 1 - 1 = s + 1 from rfl, show s + 1 - 1 = s from rfl, pow_succ]
  field_simp

/-- Density at a produced tuple: `α = |S|/N ≥ 1/(17(Dd kf)^4)`,
`S = X''.image f` (from `ProducedTuple209`'s real `N` bound, halving,
and `|S|=|X''|`; the `+1` is absorbed by `(Dd kf)^4|S|≥1`). -/
theorem density_of_produced215 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ) := by
  classical
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, _hNodd⟩ := hprod
  have hk1 : 1 ≤ kf := hdata.1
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

/-- `hk88`/`hk2` from `ThresholdData.hkbig` (verbatim derivation from
`hp1_prod209`, Sub209:660-679). -/
theorem hk88_of_threshold215 {kf : ℕ} {X Y : Finset ℤ} {d : ℕ}
    (hdata : Sub39FinalAssembly.ThresholdData kf X Y d) :
    (2 : ℝ) ^ 88 ≤ (kf : ℝ) ∧ 2 ≤ kf := by
  obtain ⟨_hkpos, _hXY, _h0Y, _hV, _hYpos, _hno, _hnear, _hdiff, _hdle,
    _hraw, hkbig⟩ := hdata
  have hC1ge : (2 : ℝ) ^ 36 ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 :=
    le_mul_of_one_le_right (pow_nonneg (by norm_num) _) (one_le_pow₀ (by norm_num))
  have hC1sq : ((2 : ℝ) ^ 36) ^ 2
      ≤ (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg (by norm_num) _) hC1ge 2
  have h2pow72 : ((2 : ℝ) ^ 36) ^ 2 = (2 : ℝ) ^ 72 := by
    rw [← pow_mul]
  have hC1sq' : (2 : ℝ) ^ 72
      ≤ (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 := by
    rw [← h2pow72]
    exact hC1sq
  have hkbig' : (115200 : ℝ) * (2 : ℝ) ^ 72 ≤ (kf : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hC1sq' (by norm_num)) hkbig
  have hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ) := by
    have h88lt : (2 : ℝ) ^ 88 < 115200 * (2 : ℝ) ^ 72 := by
      have heq : (2 : ℝ) ^ 88 = 65536 * (2 : ℝ) ^ 72 := by
        rw [show (88 : ℕ) = 16 + 72 by norm_num, pow_add]
        norm_num
      rw [heq]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    linarith [hkbig', h88lt.le]
  have hk2 : 2 ≤ kf := by
    have hC1sq1 : (1 : ℝ) ≤ (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 :=
      one_le_pow₀ (by linarith [hC1ge,
        show (1 : ℝ) ≤ (2 : ℝ) ^ 36 from one_le_pow₀ (by norm_num)])
    have h115 : (115200 : ℝ) ≤ (kf : ℝ) := by
      calc (115200 : ℝ) = 115200 * 1 := by ring
        _ ≤ 115200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 :=
            mul_le_mul_of_nonneg_left hC1sq1 (by norm_num)
        _ ≤ (kf : ℝ) := hkbig
    have h2R : (2 : ℝ) ≤ (kf : ℝ) := by linarith
    exact_mod_cast h2R
  exact ⟨hk88, hk2⟩

/-- **Produced margin `αK > 1`.** From density `α≥1/(17(Dd kf)^4)` and
Sub209's budget lemma at `α₀=1/(34(Mdbl kf)^4)`:
`log(2/α₀) ≤ 363kf`, hence `17(Dd kf)^4 ≤ exp(363kf)` and
`α·8exp(363kf) ≥ 8 > 1`. -/
theorem one_lt_alpha_mul_K215 {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hdensity : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ (S.card : ℝ)) :
    (1 : ℝ) < ((S.card : ℝ) / (N : ℝ)) * (8 * Real.exp (363 * (kf : ℝ))) := by
  classical
  have hk1 : 1 ≤ kf := by omega
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl hk1
  have hMdpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf := by linarith [hMdbl1]
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hDdne : (Sub69MdblBound.Dd kf : ℝ) ≠ 0 := hDdpos.ne'
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf)
      ≤ 250 * Real.log (kf : ℝ) + 700 :=
    Sub166AssemblyScale.log_Mdbl_le_166 kf hk2
  have hαpos : (0 : ℝ) < 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4) :=
    div_pos one_pos (mul_pos (by norm_num) (pow_pos hMdpos 4))
  have hαle : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    have h4 : (1 : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 4 := one_le_pow₀ hMdbl1
    have hmul := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 34 by norm_num)
    linarith [hmul]
  have hbudget := Sub209Hp1Prod.budget149_ineq209minus2
    (k := (kf : ℝ)) (α := 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4))
    (Mdbl := Sub69MdblBound.Mdbl kf) (C := 1400000000)
    hk88 (by exact_mod_cast hk2) hMdbl1 hlogMdbl hαpos hαle (le_refl _)
    (by norm_num) (le_refl _)
  have hℓ1 : (1 : ℝ) ≤ Real.log (2 / (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4))) :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half hαpos hαle
  have hℓ_le : Real.log (2 / (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)))
      ≤ 363 * (kf : ℝ) := by
    have hpow1 : Real.log (2 / (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)))
        ≤ (Real.log (2 / (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)))) ^ 4 := by
      have h := pow_le_pow_right₀ hℓ1 (show 1 ≤ 4 by norm_num)
      simpa using h
    have hCge : (Real.log (2 / (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)))) ^ 4
        ≤ 1400000000
          * (Real.log (2 / (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)))) ^ 4 :=
      le_mul_of_one_le_left (pow_nonneg (by linarith [hℓ1]) 4) (by norm_num)
    linarith [hpow1, hCge, hbudget]
  have hMdEq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
  have h2α : (2 : ℝ) / (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4))
      = 64 * (17 * (Sub69MdblBound.Dd kf) ^ 4) := by
    rw [hMdEq]
    field_simp
    norm_num
  have hlog64nn : (0 : ℝ) ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  have hlogXle : Real.log (17 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ 363 * (kf : ℝ) := by
    have hlogmul : Real.log (2 / (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)))
        = Real.log 64 + Real.log (17 * (Sub69MdblBound.Dd kf) ^ 4) := by
      rw [h2α, Real.log_mul (by norm_num)
        (ne_of_gt (mul_pos (by norm_num) (pow_pos hDdpos 4)))]
    linarith [hℓ_le, hlogmul, hlog64nn]
  have hexpX : 17 * (Sub69MdblBound.Dd kf) ^ 4
      ≤ Real.exp (363 * (kf : ℝ)) := by
    have h := Real.exp_le_exp.mpr hlogXle
    rwa [Real.exp_log (mul_pos (by norm_num) (pow_pos hDdpos 4))] at h
  have hαge : 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ (S.card : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast NeZero.pos N : (0 : ℝ) < (N : ℝ))]
    exact hdensity
  calc (1 : ℝ) < 8 := by norm_num
    _ ≤ (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4))
          * (8 * Real.exp (363 * (kf : ℝ))) := by
        rw [one_div, inv_mul_eq_div,
          le_div_iff₀ (mul_pos (by norm_num) (pow_pos hDdpos 4))]
        exact mul_le_mul_of_nonneg_left hexpX (by norm_num)
    _ ≤ ((S.card : ℝ) / (N : ℝ)) * (8 * Real.exp (363 * (kf : ℝ))) :=
        mul_le_mul_of_nonneg_right hαge (by positivity)

/-- `τ₁ ≥ |S|/(2K)` at a produced tuple, modulo the flagged
`InitFirstOrWeak196` (Sub209 `hp1` + Sub214 `tau1Canon_ge214`). -/
theorem tau1Canon_ge_of_produced215 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hFW : Sub196InitCases.InitFirstOrWeak196)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hkpos : 0 < kf) :
    ((X''.image f).card : ℝ) / (2 * (8 * Real.exp (363 * (kf : ℝ))))
      ≤ Sub57FinalAssembly.tau1Canon (X''.image f) := by
  classical
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  exact Sub214OffDiag.tau1Canon_ge214 hSpos (by positivity)
    (Sub214OffDiag.hp1_of_producedTuple214 hFW hprod)

/-- Per-level diagonal split: `AvgPair` level `r` ⇒ off-diagonal level `r`
(Sub214's iff proof, extracted at fixed `r`). -/
theorem offDiag_level_of_avgPair_level215 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K) (r : ℕ)
    (hAvg_r : (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1) - 1)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              - ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsplit : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = 1 + (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              - ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    have hEposNat :=
      Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44
        hSpos hτ₁pos hK hy
    have hEne : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_iff_ne_zero.mp hEposNat)
    field_simp
    ring
  have hsumsplit :
      (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
        = ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          + ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
              (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
                - ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp
  have heq : (2 * Sub44Propagation.tau44 τ₁ K (r + 1) - 1)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        - ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by ring
  rw [hsumsplit] at hAvg_r
  rw [heq]
  linarith [hAvg_r]

/-- **Assembly at produced tuples (conditional on the signed input).**
For `S=X''.image f`, `τ₁=tau1Canon S`, `K=8exp(363kf)`: level `0` is
free (Sub214); levels `1≤r<kf` follow from the Chang-main-set signed
input `hMainAll` (per level `∃Cmain`, `hMain215 ∧ hNum` verbatim).
`InitFirstOrWeak196` is **not** needed for this assembly itself (it is
needed only for the scale conclusion `τ₁≥|S|/(2K)`,
`tau1Canon_ge_of_produced215` above); `D`/`hDtail` are supplied by
`exists_chang215`. -/
theorem avgPair_levels_of_changMain215 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (D : Finset (AddChar (ZMod N) ℂ))
    (hDtail : ∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
      ‖fourierCoeff (ind215 (X''.image f)) ψ‖
        ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2)
    (hMainAll : ∀ r : ℕ, 1 ≤ r → r < kf → ∃ Cmain : ℝ,
      -Cmain ≤ (errSumPart215 (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re
      ∧ 2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) (r + 1)
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
        ≤ (((X''.image f).card : ℝ) / (N : ℝ))
            * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) r
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
        - Cmain - (N : ℝ) * ((((X''.image f).card : ℝ) / (N : ℝ)) / 2)
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)) :
    ∀ r : ℕ, r < kf →
      (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) (r + 1))
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
        ≤ ∑ y ∈ goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r,
            ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ)
              / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) := by
  classical
  intro r hrkf
  have hkpos : 0 < kf := by omega
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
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
  by_cases hr0 : r = 0
  · subst hr0
    exact Sub214OffDiag.avgPair_level_zero214 hNodd hSpos _
  · have hr1 : 1 ≤ r := by omega
    obtain ⟨Cmain, hMain, hNum⟩ := hMainAll r hr1 hrkf
    exact avgPair_level_of_changMain215 hNodd hSpos hτpos hKpos hr1 D hDtail
      hMain hNum

/-- **`OffDiagPair214` at produced tuples, levels `r<kf`** (conditional
on the signed Chang-main input `hMainAll` of
`avgPair_levels_of_changMain215`, verbatim there). -/
theorem offDiagPair_levels_of_changMain215 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (D : Finset (AddChar (ZMod N) ℂ))
    (hDtail : ∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
      ‖fourierCoeff (ind215 (X''.image f)) ψ‖
        ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2)
    (hMainAll : ∀ r : ℕ, 1 ≤ r → r < kf → ∃ Cmain : ℝ,
      -Cmain ≤ (errSumPart215 (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re
      ∧ 2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) (r + 1)
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
        ≤ (((X''.image f).card : ℝ) / (N : ℝ))
            * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) r
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
        - Cmain - (N : ℝ) * ((((X''.image f).card : ℝ) / (N : ℝ)) / 2)
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)) :
    ∀ r : ℕ, r < kf →
      (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) (r + 1) - 1)
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
        ≤ ∑ y ∈ goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r,
            (((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ)
                - ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ))
              / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) := by
  intro r hrkf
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
  exact offDiag_level_of_avgPair_level215 hSpos hτpos hKpos r
    (avgPair_levels_of_changMain215 hprod D hDtail hMainAll r hrkf)

end Erdos787Analytic.Sub215FourierPair

#print axioms Erdos787Analytic.Sub215FourierPair.pairRel215_fourier
#print axioms Erdos787Analytic.Sub215FourierPair.pairRel215_real
#print axioms Erdos787Analytic.Sub215FourierPair.sum_pair_div_eq_main_add_err215
#print axioms Erdos787Analytic.Sub215FourierPair.norm_errSum215_le_cs
#print axioms Erdos787Analytic.Sub215FourierPair.avgPair_level_of_cs215
#print axioms Erdos787Analytic.Sub215FourierPair.norm_errSumPart_tail_le
#print axioms Erdos787Analytic.Sub215FourierPair.avgPair_level_of_mainTail215
#print axioms Erdos787Analytic.Sub215FourierPair.exists_chang215
#print axioms Erdos787Analytic.Sub215FourierPair.avgPair_level_of_changMain215
#print axioms Erdos787Analytic.Sub215FourierPair.density_of_produced215
#print axioms Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215
#print axioms Erdos787Analytic.Sub215FourierPair.one_lt_alpha_mul_K215
#print axioms Erdos787Analytic.Sub215FourierPair.tau1Canon_ge_of_produced215
#print axioms Erdos787Analytic.Sub215FourierPair.avgPair_levels_of_changMain215
#print axioms Erdos787Analytic.Sub215FourierPair.offDiagPair_levels_of_changMain215
