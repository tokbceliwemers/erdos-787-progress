import Erdos787Analytic.Sub215FourierPair
import Erdos787Analytic.Sub216L2Pair
import Erdos787Analytic.Sub219ModelSq

/-!
# Sub257 scratch: per-fibre main-term vs `K` budget — arithmetic core

Scratch only: `C:\Temp\opencode\sub257_mainterm_budget.lean`
(report `C:\Temp\opencode\sub257_mainterm_alpha.md`). No edits to `proofs/`.
Verify with `lake env lean C:\Temp\opencode\sub257_mainterm_budget.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

What this file proves (all elementary, in-tree normalisation
`fourierCoeff f ψ = (card G)⁻¹ ∑ x, f x * conj (ψ x)`):

* `norm_errPart_le_257`: per-fibre absolute tail bound
  `‖errPart_Φ(V)‖ ≤ N·U·|V|` when `‖Ŝ(ψ+ψ)‖ ≤ U` on `Φ`
  (from Sub215 `norm_errPart215_le` + Parseval
  `sum_norm_sq_coeff_ind215`). NOTE: in this normalisation the bound is
  `N·U·|V|`, not `U·|V|/N`.
* Threshold algebra: `N·U·v ≤ (α/2)v²` iff `2NU ≤ αv`
  (`tail_bound_le_half_257`, `threshold_of_tail_le_half_257`);
  corollary `norm_errPart_le_halfMain_257`.
* `two_mul_N_le_of_main_tri_257`: the *main-spectrum* triangle bound
  (`U = α`) can be `≤ (α/2)v²` only if `v ≥ 2N` — impossible for
  `V ⊆ S ⊆ ZMod N`. So the signed main term cannot be triangle-bounded.
* `lt_sqrt_alpha_257`/`threshold_sqrt_alpha_gt_257`: for `η = √α`
  (`0<α<1`) the tail threshold `2N√α > 2|S| ≥ |V|` for every fibre:
  no fibre qualifies. `eta219_threshold_257`: for `η² ≤ α²/32` the
  threshold is `≤ |S|/2`.
* `two_mul_N_eta_le_half_tau_257`: the sharp Sub219 form — from the
  cleared-denominator bound
  `16·a·N²·|S|^{r+1}·η² ≤ τ(r)³·#good_r` (i.e. `η² ≤ term219 r`,
  Sub219ModelSq `term219`, after clearing the positive denominator),
  `#good_r ≤ |S|^r` (Sub214 `card_goodPrefixes_le214`) and
  `τ(r) ≤ |S|` one gets `2Nη ≤ τ(r)/2`. Hence the *tail* half of the
  per-fibre `(α/2)|V|²` budget DOES close with `η = η219` on every good
  fibre (`norm_errPart_out_le_halfMain_257`).
* `sum_pow_four_le_257`: abstract `Σᵢ aᵢ⁴ ≤ α² Σᵢ aᵢ²` when `|aᵢ| ≤ α`
  — with Parseval `Σ|Ŝ|² = α` this is the best bound `Σ|Ŝ|⁴ ≤ α³`
  available from coefficient size alone; `hp1` on `S` gives no better
  bound (report §3: subgroup extremals).
* `diag_half_main_257`: diagonal `pair(V) ≥ |V|` gives the half-main
  error bound `-Re(err) ≤ (α/2)|V|²` exactly when `α|V| ≤ 2`.
* `one_lt_two_tau44_succ_257`: at hp1 scale
  (`τ₁ ≥ |S|/(2K)`, `|S| > K(2K)^r`, `1 ≤ r`) one has
  `1 < 2τ(r+1)`, so the diagonal bound `pair/|E| ≥ 1` does NOT reach
  the `AvgPairWeak231` target `2τ(r+1)` (Sub231WeakFibre:127).
* `split_sum_closes_257`/`split_diag_obstruction_257`: the abstract
  two-regime split arithmetic and its diagonal obstruction.
* `tau_div_K_le_257` applied at `c = 2, 8`: the `αK` budget
  (`τ(r)/K ≤ ατ(r)/2` resp. `/8`); `eight_le_alphaK_produced_257`
  restates Sub216 `eight_le_alpha_mul_K216` at produced tuples.
* `avgPairWeak_level_of_total_half_err_257`: CONDITIONAL assembly —
  if the *total* per-fibre signed error satisfies
  `Re(err215 S E_y) ≥ -(α/2)|E_y|²` on `good_r` and `2 ≤ αK`, then the
  weak level bound holds. The hypothesis is exactly what the triangle
  bounds above cannot prove (main part) — see report for the exact
  remaining input `TripleTau218` (Sub218) at `D = D219` (Sub219).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub219ModelSq
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub264MainTermBudget

set_option maxRecDepth 8192

/-! ## §1. Per-fibre absolute tail bound in the in-tree normalisation -/

/-- **Per-fibre absolute error bound outside a character set**:
if `‖Ŝ(ψ+ψ)‖ ≤ U` for `ψ ∈ Φ`, then
`‖errPart_Φ(V)‖ ≤ N·U·|V|`. (Sub215 `norm_errPart215_le` + Parseval
`sum_norm_sq_coeff_ind215`.) -/
theorem norm_errPart_le_257 {N : ℕ} [NeZero N] (S V : Finset (ZMod N))
    (Φ : Finset (AddChar (ZMod N) ℂ)) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ≤ U) :
    ‖errPart215 S V Φ‖ ≤ (N : ℝ) * U * (V.card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsum : (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
        * ‖fourierCoeff (ind215 V) ψ‖ ^ 2)
      ≤ U * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 V) ψ‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ψ hψ =>
      mul_le_mul_of_nonneg_right (hU ψ hψ) (sq_nonneg _)
  have hparseval : (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 V) ψ‖ ^ 2)
      ≤ (V.card : ℝ) / (N : ℝ) := by
    rw [← sum_norm_sq_coeff_ind215 V]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Φ)
      (fun ψ _ _ => sq_nonneg _)
  refine le_trans (norm_errPart215_le S V Φ) ?_
  calc (N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
        * ‖fourierCoeff (ind215 V) ψ‖ ^ 2
      ≤ (N : ℝ) ^ 2 * (U * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 V) ψ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (N : ℝ) ^ 2 * (U * ((V.card : ℝ) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hparseval hU0) (by positivity)
    _ = (N : ℝ) * U * (V.card : ℝ) := by field_simp

/-! ## §2. Threshold algebra -/

/-- Tail bound `≤` half main term, sufficient direction:
`2NU ≤ αv` implies `N·U·v ≤ (α/2)v²`. -/
theorem tail_bound_le_half_257 {α N U v : ℝ} (hv : 0 ≤ v)
    (h : 2 * N * U ≤ α * v) : N * U * v ≤ (α / 2) * v ^ 2 := by
  have hnn : 0 ≤ (v / 2) * (α * v - 2 * N * U) :=
    mul_nonneg (by linarith) (by linarith)
  have heq : (α / 2) * v ^ 2 = N * U * v + (v / 2) * (α * v - 2 * N * U) := by ring
  rw [heq]
  exact le_add_of_nonneg_right hnn

/-- Necessary direction: `N·U·v ≤ (α/2)v²` (with `α,v > 0`) forces
the threshold `2NU ≤ αv`. -/
theorem threshold_of_tail_le_half_257 {α N U v : ℝ} (hv : 0 < v)
    (h : N * U * v ≤ (α / 2) * v ^ 2) : 2 * N * U ≤ α * v := by
  by_contra hc
  push_neg at hc
  have hpos : 0 < v * (2 * N * U - α * v) := mul_pos hv (sub_pos.mpr hc)
  have heq : v * (2 * N * U - α * v) = 2 * (N * U * v) - α * v ^ 2 := by ring
  rw [heq] at hpos
  ring_nf at hpos h
  linarith

/-- **Per-fibre half-main bound for a partial error**: if
`‖Ŝ(ψ+ψ)‖ ≤ αη` on `Φ` and `2Nη ≤ |V|`, then
`‖errPart_Φ(V)‖ ≤ (α/2)|V|²`. -/
theorem norm_errPart_le_halfMain_257 {N : ℕ} [NeZero N] (S V : Finset (ZMod N))
    (Φ : Finset (AddChar (ZMod N) ℂ)) {α η : ℝ} (hα : 0 ≤ α) (hη : 0 ≤ η)
    (hU : ∀ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ≤ α * η)
    (hthr : 2 * (N : ℝ) * η ≤ (V.card : ℝ)) :
    ‖errPart215 S V Φ‖ ≤ (α / 2) * (V.card : ℝ) ^ 2 := by
  refine le_trans (norm_errPart_le_257 S V Φ (mul_nonneg hα hη) hU) ?_
  have h2 : 2 * (N : ℝ) * (α * η) ≤ α * (V.card : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hthr hα
    ring_nf at h ⊢
    linarith
  exact tail_bound_le_half_257 (Nat.cast_nonneg _) h2

/-- **Main-spectrum triangle impossibility**: with `U = α` (the trivial
bound `‖Ŝ‖ ≤ α` on the main spectrum), `N·α·v ≤ (α/2)v²` forces
`2N ≤ v`. Since `v = |E_y| ≤ |S| ≤ N`, the triangle bound on the main
spectrum can never give the half-main budget. -/
theorem two_mul_N_le_of_main_tri_257 {α N v : ℝ} (hα : 0 < α) (hv : 0 < v)
    (h : N * α * v ≤ (α / 2) * v ^ 2) : 2 * N ≤ v := by
  by_contra hc
  push_neg at hc
  have hpos : 0 < α * v * (2 * N - v) :=
    mul_pos (mul_pos hα hv) (sub_pos.mpr hc)
  ring_nf at hpos h
  linarith

/-! ## §3. Chang thresholds: `η = √α`, `η² ≤ α²/32`, and the sharp η219 bound -/

/-- `α < √α` for `0 < α < 1`. -/
theorem lt_sqrt_alpha_257 {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    α < Real.sqrt α := by
  have hsq : α ^ 2 < α := by
    have h := mul_pos hα (sub_pos.mpr hα1)
    nlinarith [h]
  have h := Real.sqrt_lt_sqrt (sq_nonneg α) hsq
  rwa [Real.sqrt_sq hα.le] at h

/-- **The `η = √α` threshold exceeds every fibre**: `2N√α > 2αN = 2|S|`,
so `2N√α ≤ |V|` is impossible for `|V| ≤ |S| = αN`. -/
theorem threshold_sqrt_alpha_gt_257 {α N v : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hN : 0 < N) (hv : v ≤ α * N) : v < 2 * N * Real.sqrt α := by
  have h := lt_sqrt_alpha_257 hα hα1
  have hmul := mul_lt_mul_of_pos_left h (show (0 : ℝ) < 2 * N by linarith)
  have heq : (2 * N) * α = 2 * (α * N) := by ring
  have hαNnn : 0 ≤ α * N := mul_nonneg hα.le hN.le
  ring_nf at hv hmul heq hαNnn ⊢
  linarith

/-- For `η² ≤ α²/32` the threshold satisfies `2Nη ≤ αN/2 = |S|/2`. -/
theorem eta219_threshold_257 {α N η : ℝ} (hα : 0 ≤ α) (hN : 0 ≤ N) (hηnn : 0 ≤ η)
    (hη2 : η ^ 2 ≤ α ^ 2 / 32) : 2 * N * η ≤ (α * N) / 2 := by
  have h2η : 2 * η ≤ α / 2 := by
    by_contra hc
    push_neg at hc
    have hlt : (α / 2) ^ 2 < (2 * η) ^ 2 :=
      pow_lt_pow_left₀ hc (by linarith) (by norm_num)
    nlinarith [hlt, hη2, sq_nonneg α]
  calc 2 * N * η = N * (2 * η) := by ring
    _ ≤ N * (α / 2) := mul_le_mul_of_nonneg_left h2η hN
    _ = (α * N) / 2 := by ring

/-- **Sharp η219 threshold (abstract cleared form)**: from
`16·a·N²·s^{r+1}·η² ≤ τ³·G` with `1 ≤ a`, `G ≤ s^r`, `0 ≤ τ ≤ s`,
`s > 0`, conclude `2Nη ≤ τ/2`. (Instantiation: `a = r+1`,
`s = |S|`, `τ = τ(r)`, `G = #good_r`, `η² ≤ term219` cleared.) -/
theorem two_mul_N_eta_le_half_tau_257 {s τ G N η a : ℝ} {r : ℕ}
    (hs : 0 < s) (hτnn : 0 ≤ τ) (hτs : τ ≤ s) (hGnn : 0 ≤ G) (hG : G ≤ s ^ r)
    (ha : 1 ≤ a) (hNnn : 0 ≤ N) (hηnn : 0 ≤ η)
    (hη2 : 16 * a * N ^ 2 * s ^ (r + 1) * η ^ 2 ≤ τ ^ 3 * G) :
    2 * N * η ≤ τ / 2 := by
  have hsnn : 0 ≤ s := hs.le
  have hspow : 0 < s ^ (r + 1) := pow_pos hs _
  have h1 : 16 * a * N ^ 2 * s ^ (r + 1) * η ^ 2 ≤ τ ^ 2 * s ^ (r + 1) := by
    refine le_trans hη2 ?_
    calc τ ^ 3 * G ≤ τ ^ 3 * s ^ r :=
          mul_le_mul_of_nonneg_left hG (pow_nonneg hτnn 3)
      _ = τ ^ 2 * (τ * s ^ r) := by ring
      _ ≤ τ ^ 2 * (s * s ^ r) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hτs (pow_nonneg hsnn r))
            (pow_nonneg hτnn 2)
      _ = τ ^ 2 * s ^ (r + 1) := by rw [pow_succ]; ring
  have hbase : 0 ≤ 16 * N ^ 2 * s ^ (r + 1) * η ^ 2 := by positivity
  have hge : 16 * N ^ 2 * s ^ (r + 1) * η ^ 2
      ≤ 16 * a * N ^ 2 * s ^ (r + 1) * η ^ 2 := by
    have h := mul_le_mul_of_nonneg_right ha hbase
    ring_nf at h ⊢
    linarith
  have hle : 16 * N ^ 2 * η ^ 2 * s ^ (r + 1) ≤ τ ^ 2 * s ^ (r + 1) := by
    have h := le_trans hge h1
    ring_nf at h ⊢
    linarith
  have h2 : 16 * N ^ 2 * η ^ 2 ≤ τ ^ 2 := le_of_mul_le_mul_right hle hspow
  have h3 : (2 * N * η) ^ 2 ≤ (τ / 2) ^ 2 := by nlinarith [h2]
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h3 (by linarith))

/-- **Tail half-main bound on good fibres at `η219`**: under the
Sub219 cleared threshold bound at level `r` and the tail coefficient
bound `‖Ŝ_ind(ψ+ψ)‖ ≤ α·η` on `outSet216 D`, every good fibre satisfies
`‖errPart_{out}(E_y)‖ ≤ (α/2)|E_y|²` (per fibre, triangle). The main
spectrum part is not bounded here (see `two_mul_N_le_of_main_tri_257`). -/
theorem norm_errPart_out_le_halfMain_257 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K η : ℝ} (hτ₁ : 0 < τ₁) (hK : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (D : Finset (AddChar (ZMod N) ℂ)) (hSpos : 0 < S.card)
    (hU : ∀ ψ ∈ outSet216 D,
      ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ≤ (((S.card : ℝ) / (N : ℝ)) * η))
    (hηnn : 0 ≤ η)
    (hη2 : 16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1) * η ^ 2
      ≤ (Sub44Propagation.tau44 τ₁ K r) ^ 3
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
    (hτs : Sub44Propagation.tau44 τ₁ K r ≤ (S.card : ℝ))
    {y : Fin r → ZMod N} (hy : y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r) :
    ‖errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) (outSet216 D)‖
      ≤ ((((S.card : ℝ) / (N : ℝ)) / 2)
        * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2) := by
  classical
  have hspos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hτpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁ hK r
  have hGle : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (S.card : ℝ) ^ r := by
    exact_mod_cast Sub214OffDiag.card_goodPrefixes_le214 S
      (Sub44Propagation.tau44 τ₁ K) r
  have hthrτ : 2 * (N : ℝ) * η ≤ Sub44Propagation.tau44 τ₁ K r / 2 :=
    two_mul_N_eta_le_half_tau_257 hspos hτpos.le hτs (Nat.cast_nonneg _) hGle
      (by
        have h1 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
        linarith)
      hNpos.le hηnn hη2
  have hτle : Sub44Propagation.tau44 τ₁ K r
      ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
    Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy
  have hthr : 2 * (N : ℝ) * η
      ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by linarith
  have hαnn : 0 ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact norm_errPart_le_halfMain_257 S _ (outSet216 D) hαnn hηnn hU hthr

/-! ## §4. `Σ|Ŝ|⁴`-type bounds from coefficient size alone -/

/-- `Σᵢ aᵢ⁴ ≤ α²·Σᵢ aᵢ²` when `|aᵢ| ≤ α`. With Parseval
`Σ_ψ |Ŝ(ψ)|² = α` and `|Ŝ(ψ)| ≤ α` this gives the best possible
`Σ_ψ |Ŝ(ψ)|⁴ ≤ α³` from size alone (report §3). -/
theorem sum_pow_four_le_257 {ι : Type*} (s : Finset ι) (a : ι → ℝ) {α : ℝ}
    (ha : ∀ i ∈ s, |a i| ≤ α) :
    ∑ i ∈ s, (a i) ^ 4 ≤ α ^ 2 * ∑ i ∈ s, (a i) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hsq : (a i) ^ 2 ≤ α ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (a i)) (ha i hi) 2
    rwa [sq_abs] at h
  have heq : (a i) ^ 4 = (a i) ^ 2 * (a i) ^ 2 := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-! ## §5. Diagonal regime and the split obstruction -/

/-- Diagonal `pair(V) ≥ |V|` gives the half-main error bound
`-(α/2)|V|² ≤ pair - α|V|²` exactly in the range `α|V| ≤ 2`. -/
theorem diag_half_main_257 {α v p : ℝ} (hv : 0 ≤ v) (hαv : α * v ≤ 2)
    (hp : v ≤ p) : -((α / 2) * v ^ 2) ≤ p - α * v ^ 2 := by
  have hnn : 0 ≤ v * (2 - α * v) := mul_nonneg hv (by linarith)
  nlinarith [hnn, hp]

/-- **Diagonal obstruction at hp1 scale**: if `τ₁ ≥ s/(2K)` and
`s > K(2K)^r` (`1 ≤ r`), then `1 < 2τ(r+1)`, so the diagonal bound
`pair/|E| ≥ 1` (Sub214 `one_le_pair_div_card214`) does not reach the
`AvgPairWeak231` target `2τ(r+1)`. -/
theorem one_lt_two_tau44_succ_257 {τ₁ K s : ℝ} {r : ℕ} (hr : 1 ≤ r) (hK : 0 < K)
    (hτ₁ : s / (2 * K) ≤ τ₁) (hbig : K * (2 * K) ^ r < s) :
    1 < 2 * Sub44Propagation.tau44 τ₁ K (r + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  rw [two_mul_tau44_succ215 hK (by omega : 1 ≤ t + 1)]
  have htau : Sub44Propagation.tau44 τ₁ K (t + 1) = τ₁ / (2 * K) ^ t := rfl
  rw [htau, div_div]
  have hK2 : 0 < 2 * K := by linarith
  have hgt : K * (2 * K) ^ t < τ₁ := by
    have h1 : K * (2 * K) ^ t < s / (2 * K) := by
      rw [lt_div_iff₀ hK2]
      have heq : K * (2 * K) ^ t * (2 * K) = K * (2 * K) ^ (t + 1) := by
        rw [pow_succ]; ring
      rw [heq]
      exact hbig
    exact lt_of_lt_of_le h1 hτ₁
  rw [lt_div_iff₀ (mul_pos (pow_pos hK2 t) hK), one_mul]
  have heq : (2 * K) ^ t * K = K * (2 * K) ^ t := by ring
  rw [heq]
  exact hgt

/-- Abstract split arithmetic: if the diagonal bound `1` and the
large-fibre bound `αT/2` both dominate the target `2τ'`, the split
closes in sum. -/
theorem split_sum_closes_257 {ns nl α T τ' : ℝ} (hns : 0 ≤ ns) (hnl : 0 ≤ nl)
    (h1 : 2 * τ' ≤ 1) (hT : 2 * τ' ≤ α * T / 2) :
    2 * τ' * (ns + nl) ≤ ns * 1 + nl * (α * T / 2) := by
  have e1 := mul_le_mul_of_nonneg_right h1 hns
  have e2 := mul_le_mul_of_nonneg_right hT hnl
  nlinarith [e1, e2]

/-- Diagonal obstruction in sum form: if `1 < 2τ'` and there is at
least one small fibre, the diagonal contribution `ns·1` is strictly
below the target share `2τ'·ns`. Hence no threshold `T` makes the
(diagonal | Fourier-triangle) split close when `2τ(r+1) > 1`. -/
theorem split_diag_obstruction_257 {ns τ' : ℝ} (hns : 0 < ns) (h : 1 < 2 * τ') :
    ns * 1 < 2 * τ' * ns := by
  have hmul := mul_lt_mul_of_pos_right h hns
  nlinarith [hmul]

/-! ## §6. The `αK` budget -/

/-- Generic budget: `c ≤ αK` implies `τ/K ≤ ατ/c`. -/
theorem tau_div_K_le_257 {α K τ c : ℝ} (hc : 0 < c) (hK : 0 < K) (hτ : 0 ≤ τ)
    (hαK : c ≤ α * K) : τ / K ≤ (α * τ) / c := by
  rw [div_le_iff₀ hK]
  have h1 : τ ≤ τ * (α * K) / c := by
    rw [le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hαK hτ
  have heq : (α * τ) / c * K = τ * (α * K) / c := by ring
  rw [heq]
  exact h1

/-- Relative-error budget at `αK ≥ 8`: `1 - 1/(αK) ≥ 7/8`. I.e. the
averaged error may lose at most the fraction `1 - 1/(αK)` of the
main-term lower bound `ατ(r)#good_r` (report §2). -/
theorem seven_eighths_le_one_sub_inv_257 {αK : ℝ} (h : 8 ≤ αK) :
    7 / 8 ≤ 1 - (αK)⁻¹ := by
  have hpos : (0 : ℝ) < αK := by linarith
  have hinv : (αK)⁻¹ ≤ 8⁻¹ := inv_anti₀ (by norm_num) h
  norm_num at hinv ⊢
  linarith

/-- Produced-scale budget `8 ≤ αK` at `S = X''.image f`
(Sub216 `eight_le_alpha_mul_K216` + Sub215 density/`hk88`). -/
theorem eight_le_alphaK_produced_257 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (8 : ℝ) ≤ (((X''.image f).card : ℝ) / (N : ℝ))
      * (8 * Real.exp (363 * (kf : ℝ))) := by
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  exact eight_le_alpha_mul_K216 hk88 hk2 (density_of_produced215 hprod)

/-! ## §7. Conditional per-fibre assembly (exact sufficient hypothesis) -/

/-- **Conditional weak level bound from a total per-fibre half-main
error bound**: if `Re(err215 S E_y) ≥ -(α/2)|E_y|²` for every
`y ∈ good_r` (`α = |S|/N`) and `2 ≤ αK`, then
`2τ(r+1)·#good_r ≤ Σ_{good_r} pair_y/|E_y|`
(the level form of Sub231 `AvgPairWeak231`). Proof: per fibre
`pair/|E| = α|E| + Re(err)/|E| ≥ (α/2)|E| ≥ (α/2)τ(r) ≥ 2τ(r+1)`
(Sub215 `pairRel215_real`, `two_mul_tau44_succ215`). The hypothesis
`herr` is exactly what the triangle bounds of §2–§3 cannot supply
(main spectrum) and what `TripleTau218` (Sub218) supplies only in
summed, `M_D`-split form — see report. -/
theorem avgPairWeak_level_of_total_half_err_257 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁ : 0 < τ₁) (hK : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (hαK : 2 ≤ ((S.card : ℝ) / (N : ℝ)) * K)
    (herr : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      -((((S.card : ℝ) / (N : ℝ)) / 2)
        * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)
      ≤ (err215 S (Sub38ExtensionEnergy.extSet38 S r y)).re) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : 0 ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hper : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      (2 * Sub44Propagation.tau44 τ₁ K (r + 1) : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    have hτpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
      Sub44Propagation.tau44_pos hτ₁ hK r
    have hτle : Sub44Propagation.tau44 τ₁ K r
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy
    have hepos : (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      lt_of_lt_of_le hτpos hτle
    have htarget : 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
        ≤ (((S.card : ℝ) / (N : ℝ)) / 2) * Sub44Propagation.tau44 τ₁ K r := by
      rw [two_mul_tau44_succ215 hK hr]
      have h := tau_div_K_le_257 (show (0 : ℝ) < 2 by norm_num) hK hτpos.le hαK
      have heq : (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r) / 2
          = (((S.card : ℝ) / (N : ℝ)) / 2) * Sub44Propagation.tau44 τ₁ K r := by ring
      rwa [heq] at h
    have hreal := pairRel215_real hNodd S (Sub38ExtensionEnergy.extSet38 S r y)
    rw [pairRel215_eq_pairEnergy38 S r y] at hreal
    have herrE := herr y hy
    have hge : (((S.card : ℝ) / (N : ℝ)) / 2)
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      rw [hreal, le_div_iff₀ hepos]
      ring_nf at herrE ⊢
      linarith
    refine le_trans htarget ?_
    refine le_trans ?_ hge
    exact mul_le_mul_of_nonneg_left hτle (by linarith [hαnn])
  have hconst : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        (2 * Sub44Propagation.tau44 τ₁ K (r + 1) : ℝ))
      = (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hconst]
  exact Finset.sum_le_sum hper

end Erdos787Analytic.Sub264MainTermBudget

#print axioms Erdos787Analytic.Sub264MainTermBudget.norm_errPart_le_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.threshold_of_tail_le_half_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.norm_errPart_le_halfMain_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.two_mul_N_le_of_main_tri_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.lt_sqrt_alpha_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.threshold_sqrt_alpha_gt_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.eta219_threshold_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.two_mul_N_eta_le_half_tau_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.norm_errPart_out_le_halfMain_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.sum_pow_four_le_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.diag_half_main_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.one_lt_two_tau44_succ_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.split_sum_closes_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.split_diag_obstruction_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.tau_div_K_le_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.seven_eighths_le_one_sub_inv_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.eight_le_alphaK_produced_257
#print axioms Erdos787Analytic.Sub264MainTermBudget.avgPairWeak_level_of_total_half_err_257
