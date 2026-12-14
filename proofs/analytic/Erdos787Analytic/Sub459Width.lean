import Erdos787Analytic.Sub457Iter
import Erdos787Analytic.BohrSets
import Erdos787Analytic.BernsteinChang
import Erdos787Analytic.Sub346Width

/-!
# Sub458 — paper width `W`, orbit compression `COMP458`, Chang audit, deficit

Scratch only: `C:\Temp\opencode\sub458_width.lean`.
Namespace `Erdos787Analytic.Sub459Width`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub458_width.lean` (retry once).

## (1) What "width" is in the paper (verbatim)

`paper/luna_1_13_proof_2026-12-10.md` §§5–6 (lines 296–336):

> ## 5. Density ledger, orbit compression
>
> Each step: $\alpha_{s+1}\ge(1+g_s)\alpha_s$, $0\le g_s\le1$,
> $\alpha_t\le1$ ⇒ $\sum_s g_s\le2\log(1/\alpha_0)=O(L_0)$
> ($\log(1+g)\ge g/2$; Lean-checked, §8). Number of steps
> $t=O(k^2L_0)$ (min gain $k^{-2}$), grid steps $t_G=O(kL_0)$.
>
> Total auxiliary rank (physical rank $\le(2t+1)U$; frequencies are
> source characters composed with $\psi^{\pm1}$, $\psi(x)=2x$ an
> automorphism in odd order, exponents in $[-t,t]$; pullback
> $(1_{2\widetilde A}*\mu_{B'})(2z)=(1_{\widetilde A}*\mu_{B'/2})(z)$
> exact). Rank is bounded **before** widths, so there is no circularity:
> $\log(2d_s)=O(\log(2k))$ in every scale condition.
>
> $$
> U\ \ll\ k^{10}L_0H_0^6+k^9L_0H_0^9+k^8L_0H_0^6+k^6L_0H_0^8
> =O\!\bigl(k^{10}(\log(2k))^7\bigr),
> \tag{20′}
> $$
> using $(\log(2k))^3=O(k)$ to absorb the G term. Width:
> $$
> W:=\log(2/\rho_t)
> =O(k^3L_0H_0+k^2L_0H_0^2+k^2L_0\log H_0)
> =O\!\bigl(k^3(\log(2k))^2\bigr),
> \tag{21}
> $$
> sampler contributing only $\log r+\log D$ per application.
>
> ## 6. Configuration threshold
>
> At the trichotomy alternative (§1.2), collision probability
> $\le\binom{k}{2}/\min_i|X_i|$ and orbit compression
> $\log\min_i|X_i|\ge\log|G|-O(U(W+t+kH_0))-O(L_0)$ (the $O(k^2L_0)$
> collision reserve is lower-order). Suffices:
> $$
> \log|G|\ge C\{k^2L_0+U(W+t+kH_0)\}\le C'k^{13}(\log(2k))^9,
> \tag{24}
> $$
> leading term $UW=O(k^{13}\log^9(2k))$; $U(t+kH_0)=O(k^{12}\log^8)$
> lower order.

Same at `paper/luna_1_15_integrated_proof_2026-12-04.md` (19), (22)–(24):

> $W:=\log(2/\rho_t)=O(k^3L_0H_0+k^2L_0H_0^2)=O(k^3(\log(2k))^2)$. (19)
>
> For each terminal box $B^{(i)}$, the orbit-volume estimate is
> $|B^{(i)}|/|G|\ge(2^{-2t-1}\rho_i\rho_t/8)^U$, $\log(1/\rho_i)=O(kH_0)$. (22)
>
> For each source character constrain only its $\psi^{-t-1}$ translate at
> width $2^{-2t-1}\rho_i\rho_t$; $|z^m-1|\le m|z-1|$ enforces all orbit
> constraints from exponent $-t-1$ through $t$. Beker's Bohr-volume
> Lemma B.7 on the U source characters gives (22).
>
> $\log\min_i|X_i|\ge\log|G|-CU(W+t+kH_0)-O(L_0)$. (23)

and the source note `paper/bohr_orbit_compression.md` §1:

> For each source character $\chi$, impose the single condition
> $|(\chi\circ\psi^{-t-1})(x)-1|\le2^{-2t-1}r$.
> For $-t-1\le a\le t$, $(\chi\circ\psi^a)(x)=((\chi\circ\psi^{-t-1})(x))^{2^{a+t+1}}$.
> $|z^j-1|\le j|z-1|$ shows the single tightened condition implies every
> required constraint from this source. Thus
> $\mu_G(\mathrm{Bohr}(\Gamma_t\cup(\Gamma_t\circ\psi^{-1});r))\ge(2^{-2t-1}r/8)^U$,
> by Beker's Lemma B.7 applied to the contained Bohr set with at most $U$
> characters.

**Conclusions on terminology.** Paper *width* is the scalar
`W = log(2/ρ_t)` — a log-radius, **not** a character count `|D|`.
The character-side quantity is the *source budget*
`U = 1 + Σ_s |Δ_s|` (luna_1_15 (17)–(18): every physical frequency is
`χ∘ψ^a`, `|a|≤t`, for a source `χ`; physical rank `≤(2t+1)U`).
Volume cost is the product `U·W` (plus `U·(t+kH₀)` overhead).
Handoff §4's "`log width cost O(k³H²)`" is exactly (21); the
threshold `O(k¹³H⁹)` is `U·W` with `U=O(k¹⁰H⁷)`.

`Sub346Width.Width270` is unrelated: the slice-width ratio
`(100r'+1)/(100r'-1)·sliceLo < sliceHi` for doubled cubes over distinct
odd primes (Sub346Width §1: the field is false as stated). Not imported
as a notion below (import only, as instructed).

## (2) COMP458 and the two obstructions

* `comp458` formalises the orbit-compression datum in the exact form
  `Sub457Iter.vol455_of_compression_bound` consumes
  (`bohrSet D ρ' ⊆ bohrSet Γ ρ`, `(D.card)≤U`, `log(10/ρ')≤W'`):
  `D` = tightened source characters `χ∘ψ^{-t-1}`, `ρ' = r/2^(2t+1)`,
  under the paper's representation hypothesis (each `γ∈Γ` is a power
  `(ξ x)^j`, `j≤2^(2t+1)`, of a tightened source). The power estimate
  `‖z^j-1‖≤j‖z-1‖` (`‖z‖=1`) is `norm_pow_sub_one_le458`.
  Hence `vol458`/`vol458_min`: `|B(Γ,r)| ≥ N·exp(-U·(W+3+(2t+1)))`
  with `W = paperWidth458 r = log(2/r)`, constant `10` (in-tree B.7)
  in place of paper `8`, and `log(10/ρ') = log(2/r)+log5+(2t+1)log2
  ≤ W+3+(2t+1)`. `paper_cost458`/`vol458_paper_budget` is the
  conditional arithmetic of (20′)(21)(24): given the paper budgets
  `U≤k¹⁰H⁷`, `W≤k³H²`, `t≤k²H`, cost `≤5·k¹³H⁹`. These budgets are
  *hypotheses* here (in-tree: `Swarm14RankWidth`-checked given budgets);
  the Lean Row gain `~k⁻⁷` does not give `t=O(k²H)` (see deficit).

* **Dissociated/Chang route gives no such datum.**
  `bohr_mono_freq458`: `D⊆Γ ⇒ B(Γ,ρ)⊆B(D,ρ)` — the *reverse*
  inclusion. A maximal dissociated spanning `D⊆Γ`
  (`Sub457Iter.exists_dissociated_span455`) therefore gives no
  `B(D,ρ')⊆B(Γ,ρ)` by itself, and `AddSubgroup.closure` spanning has
  no coefficient bound (orbit powers have `j≤2^(2t+1)`).
  `chang_card_upper458` (from `BernsteinChang` /
  `Sub457Iter.chang455`): a dissociated `σ` in the `η`-large spectrum
  satisfies `|σ| ≤ 2·log(N/|A|)/η²`. `chang_rhs_exceeds458`: if
  `η²≤k⁻⁷` (phase-2 gain scale `ε²δc`, `ε≈k⁻²`, `δc≈k⁻³` in the
  handoff's Row accounting; with the `α` factor of
  `Sub457Iter.chang455` it is only smaller) and `log(N/|A|)≥H`, the
  Chang right-hand side exceeds `k³H²` by factor `2k⁴/H`. So Chang
  *permits* `k⁷`-scale dissociated sets; it does not produce
  `|D|=O(k³H²)`, let alone the orbit datum. (It also does not prove
  none exists — it is an upper bound that is too weak.)

* **Deficit458 (orbit form of `volume_deficit455`).**
  `paperWidth_ge_of_floor_steps458`: literal floor265 steps
  (`log ρ_{s+1}⁻¹ ≥ log ρ_s⁻¹+2`, `Sub457Iter.log_inv_floor_step455`
  cumulated by `cum_log_inv455`) give `W_nR = log(2/ρ_{nR}) ≥ nR`.
  `deficit458_of_floor458`: if moreover the source budget saturates
  at Row scale `U ≥ A·k⁷·H` with `nR ≥ A·k⁷·H` and
  `A² > 4194304·C`, then `U·W > C·k¹³·H⁹` (using
  `H442_pow7_le455 : H⁷ ≤ 4194304·k`). I.e. even with orbit
  compression replacing physical rank by `U`, the *literal* Lean
  recursion (gain `k⁻⁷` ⇒ `~k⁷H` Row steps, each contributing a
  source and `≥+2` to `W`) overshoots the paper threshold by factor
  `≈(A²/C)·k/H⁷`. Closing it needs the paper inputs this file does
  not manufacture: per-step gain `≫k⁻²` (so `t=O(k²H)`, `W=O(k³H²)`
  by (21)'s per-step costs `O(kH)`/`O(kH²)`), which the corrected
  in-tree Row gain does not supply.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub296SandersRel

namespace Erdos787Analytic.Sub459Width

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Definitions: paper width and orbit radius -/

/-- Paper width (luna_1_13 (21), luna_1_15 (19)): `W := log(2/ρ)`. -/
def paperWidth458 (ρ : ℝ) : ℝ := Real.log (2 / ρ)

/-- Orbit-tightened radius (bohr_orbit_compression §1):
`ρ' = 2^{-2t-1}·r`. -/
def orbitRadius458 (t : ℕ) (r : ℝ) : ℝ := r / (2 : ℝ) ^ (2 * t + 1)

/-! ## §1. The power estimate `|z^j - 1| ≤ j|z-1|` -/

/-- `‖z^j - 1‖ ≤ j·‖z-1‖` for `‖z‖=1` (paper: `|z^m-1|≤m|z-1|`). -/
theorem norm_pow_sub_one_le458 {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ) :
    ‖z ^ j - 1‖ ≤ (j : ℝ) * ‖z - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hzj : ‖z ^ j‖ = 1 := by rw [norm_pow, hz, one_pow]
    have heq : z ^ (j + 1) - 1 = z ^ j * (z - 1) + (z ^ j - 1) := by
      rw [pow_succ]; ring
    have hcast : (((j + 1 : ℕ)) : ℝ) * ‖z - 1‖ =
        ‖z - 1‖ + (j : ℝ) * ‖z - 1‖ := by push_cast; ring
    rw [hcast, heq]
    calc ‖z ^ j * (z - 1) + (z ^ j - 1)‖
        ≤ ‖z ^ j * (z - 1)‖ + ‖z ^ j - 1‖ := norm_add_le _ _
      _ = ‖z - 1‖ + ‖z ^ j - 1‖ := by rw [norm_mul, hzj, one_mul]
      _ ≤ ‖z - 1‖ + (j : ℝ) * ‖z - 1‖ := add_le_add le_rfl ih

/-! ## §2. COMP458: orbit-source compression datum -/

/-- **COMP458 (orbit form).** If every `γ ∈ Γ` is a power
`(ξ x)^j` (`j ≤ 2^(2t+1)`) of a tightened source character `ξ ∈ D`
— the paper's `γ = χ∘ψ^a`, `ξ = χ∘ψ^{-t-1}`, `j = 2^(a+t+1)` —
then `B(D, 2^{-2t-1}r) ⊆ B(Γ, r)`. This is exactly the datum
`(D, ρ')` consumed by `Sub457Iter.vol455_of_compression_bound` /
`vol455`, with `|D|` the source count `U` and
`log(10/ρ') = log(10/r) + (2t+1)·log 2`. -/
theorem comp458 {Γ D : Finset (AddChar G ℂ)} {t : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hrep : ∀ γ ∈ Γ, ∃ ξ ∈ D, ∃ j : ℕ, j ≤ 2 ^ (2 * t + 1) ∧
      ∀ x : G, γ x = (ξ x) ^ j) :
    bohrSet D (orbitRadius458 t r) ⊆ bohrSet Γ r := by
  intro x hx
  rw [mem_bohrSet] at hx ⊢
  intro γ hγ
  obtain ⟨ξ, hξ, j, hj, hγeq⟩ := hrep γ hγ
  have hJpos : (0 : ℝ) < (2 : ℝ) ^ (2 * t + 1) := by positivity
  have hρ'nn : 0 ≤ orbitRadius458 t r := div_nonneg hr hJpos.le
  have hJρ' : (2 : ℝ) ^ (2 * t + 1) * orbitRadius458 t r = r := by
    unfold orbitRadius458
    field_simp [hJpos.ne']
  have hjle : (j : ℝ) ≤ (2 : ℝ) ^ (2 * t + 1) := by exact_mod_cast hj
  calc ‖γ x - 1‖ = ‖(ξ x) ^ j - 1‖ := by rw [hγeq x]
    _ ≤ (j : ℝ) * ‖ξ x - 1‖ :=
        norm_pow_sub_one_le458 (AddChar.norm_apply ξ x) j
    _ ≤ (j : ℝ) * orbitRadius458 t r :=
        mul_le_mul_of_nonneg_left (hx ξ hξ) (Nat.cast_nonneg j)
    _ ≤ (2 : ℝ) ^ (2 * t + 1) * orbitRadius458 t r :=
        mul_le_mul_of_nonneg_right hjle hρ'nn
    _ = r := hJρ'

theorem orbitRadius_pos458 {t : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < orbitRadius458 t r := by
  unfold orbitRadius458; positivity

theorem orbitRadius_le_two458 {t : ℕ} {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    orbitRadius458 t r ≤ 2 := by
  have hJpos : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * t + 1) :=
    one_le_pow₀ (by norm_num)
  unfold orbitRadius458
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * t + 1))]
  nlinarith [hr2, hJpos]

theorem log_ten_div_orbitRadius_eq458 {t : ℕ} {r : ℝ} (hr : 0 < r) :
    Real.log (10 / orbitRadius458 t r) =
      Real.log (10 / r) + ((2 * t + 1 : ℕ) : ℝ) * Real.log 2 := by
  have hJpos : (0 : ℝ) < (2 : ℝ) ^ (2 * t + 1) := by positivity
  have heq : 10 / orbitRadius458 t r =
      (10 / r) * (2 : ℝ) ^ (2 * t + 1) := by
    unfold orbitRadius458
    field_simp [hJpos.ne', hr.ne']
  rw [heq, Real.log_mul (by positivity) hJpos.ne', Real.log_pow]

/-- `log 5 ≤ 2` (via `5 ≤ exp 2`, `exp 1 ≥ 2.7`). -/
theorem log_five_le_two458 : Real.log 5 ≤ 2 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : (5 : ℝ) ≤ Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hmul : (2.7 : ℝ) * 2.7 ≤ Real.exp 1 * Real.exp 1 :=
      mul_le_mul h1 h1 (by norm_num) (Real.exp_pos 1).le
    rw [h2]; nlinarith [hmul]
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 5) h5
  rwa [Real.log_exp] at h

/-- `log(10/ρ') ≤ W + 3 + (2t+1)` where `W = log(2/r)` is the paper
width and `ρ' = 2^{-2t-1}r`: since `log(10/r) = log(2/r) + log 5
≤ W + 2` and `(2t+1)·log 2 ≤ 2t+1`. -/
theorem log_ten_div_orbitRadius_le458 {t : ℕ} {r : ℝ} (hr : 0 < r) :
    Real.log (10 / orbitRadius458 t r) ≤
      paperWidth458 r + 3 + ((2 * t + 1 : ℕ) : ℝ) := by
  have hsplit : Real.log (10 / r) = paperWidth458 r + Real.log 5 := by
    unfold paperWidth458
    have heq : (10 : ℝ) / r = (2 / r) * 5 := by field_simp; ring
    rw [heq, Real.log_mul (by positivity) (by norm_num)]
  have hcoef : ((2 * t + 1 : ℕ) : ℝ) * Real.log 2 ≤
      ((2 * t + 1 : ℕ) : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left log_two_le_one442
      (Nat.cast_nonneg _)) (by simp)
  rw [log_ten_div_orbitRadius_eq458 hr, hsplit]
  linarith [log_five_le_two458, hcoef]

/-! ## §3. Compressed volume from COMP458 -/

/-- **vol458 (compressed volume, orbit form).** Under COMP458 with
source count `|D| ≤ U`: `|B(Γ,r)| ≥ N·exp(-U·(W+3+(2t+1)))`,
`W = log(2/r)`. Constant `10` from in-tree B.7 (`BohrSets`),
`8` in the paper's (22). -/
theorem vol458 {Γ D : Finset (AddChar G ℂ)} {t : ℕ} {r U : ℝ}
    (hr0 : 0 < r) (hr2 : r ≤ 2)
    (hrep : ∀ γ ∈ Γ, ∃ ξ ∈ D, ∃ j : ℕ, j ≤ 2 ^ (2 * t + 1) ∧
      ∀ x : G, γ x = (ξ x) ^ j)
    (hDcard : (D.card : ℝ) ≤ U) (hU : 0 ≤ U) :
    (Fintype.card G : ℝ) *
        Real.exp (-(U * (paperWidth458 r + 3 + ((2 * t + 1 : ℕ) : ℝ)))) ≤
      ((bohrSet Γ r).card : ℝ) :=
  Sub457Iter.vol455_of_compression_bound
    (orbitRadius_pos458 hr0) (orbitRadius_le_two458 hr0 hr2)
    (comp458 hr0.le hrep) hDcard (log_ten_div_orbitRadius_le458 hr0) hU

/-- **vol458_min.** Density `≥ α` in `B(Γ,r)` + COMP458 ⇒
`|X'| ≥ α·N·exp(-U·(W+3+(2t+1)))` (`Sub457Iter.vol455` form). -/
theorem vol458_min {Γ D : Finset (AddChar G ℂ)} {t : ℕ} {r α U : ℝ}
    {X' : Finset G}
    (hr0 : 0 < r) (hr2 : r ≤ 2)
    (hrep : ∀ γ ∈ Γ, ∃ ξ ∈ D, ∃ j : ℕ, j ≤ 2 ^ (2 * t + 1) ∧
      ∀ x : G, γ x = (ξ x) ^ j)
    (hDcard : (D.card : ℝ) ≤ U) (hU : 0 ≤ U) (hα : 0 ≤ α)
    (hX' : α * ((bohrSet Γ r).card : ℝ) ≤ (X'.card : ℝ)) :
    α * (Fintype.card G : ℝ) *
        Real.exp (-(U * (paperWidth458 r + 3 + ((2 * t + 1 : ℕ) : ℝ)))) ≤
      (X'.card : ℝ) :=
  Sub457Iter.vol455
    (orbitRadius_pos458 hr0) (orbitRadius_le_two458 hr0 hr2)
    (comp458 hr0.le hrep) hDcard (log_ten_div_orbitRadius_le458 hr0) hU
    hα hX'

/-! ## §4. Paper budget arithmetic (conditional, (20′)(21)(24)) -/

/-- **paper_cost458.** Given the paper budgets `U ≤ k¹⁰H⁷`,
`W ≤ k³H²`, `t ≤ k²H` (luna_1_13 (20′)(21); `H = H442 k`),
the orbit volume cost is `U·(W+3+(2t+1)) ≤ 5·k¹³H⁹`.
Budgets are hypotheses: the in-tree ledger does not give
`t = O(k²H)` at the corrected Row gain (see §6). -/
theorem paper_cost458 {k : ℕ} (hk : 2 ≤ k) {U W : ℝ} {t : ℕ}
    (hU : U ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7)
    (hW : W ≤ (k : ℝ) ^ 3 * (H442 k) ^ 2)
    (ht : (t : ℝ) ≤ (k : ℝ) ^ 2 * H442 k) (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) :
    U * (W + 3 + ((2 * t + 1 : ℕ) : ℝ)) ≤
      5 * (k : ℝ) ^ 13 * (H442 k) ^ 9 := by
  set K : ℝ := (k : ℝ) with hKdef
  set H : ℝ := H442 k with hHdef
  have hK2 : (2 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast hk
  have hH1 : (1 : ℝ) ≤ H := H442_ge_one k
  have hHpos : 0 < H := H442_pos k
  have hP8 : (8 : ℝ) ≤ K ^ 3 * H ^ 2 := by
    have hK3 : (8 : ℝ) ≤ K ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK2 3
      norm_num at h ⊢; linarith [h]
    have hH2 : (1 : ℝ) ≤ H ^ 2 := by nlinarith [hH1, hHpos]
    calc (8 : ℝ) ≤ K ^ 3 := hK3
      _ = K ^ 3 * 1 := by ring
      _ ≤ K ^ 3 * H ^ 2 :=
          mul_le_mul_of_nonneg_left hH2 (by positivity)
  have hKH : (2 : ℝ) ≤ K * H := by
    calc (2 : ℝ) = 2 * 1 := by ring
      _ ≤ K * H := mul_le_mul hK2 hH1 (by norm_num) (by positivity)
  have htterm : 2 * (t : ℝ) + 1 ≤ 3 * (K ^ 3 * H ^ 2) := by
    have hPge : 2 * (K ^ 2 * H) ≤ K ^ 3 * H ^ 2 := by
      have heq : K ^ 3 * H ^ 2 = (K ^ 2 * H) * (K * H) := by ring
      rw [heq]
      calc 2 * (K ^ 2 * H) = (K ^ 2 * H) * 2 := by ring
        _ ≤ (K ^ 2 * H) * (K * H) :=
            mul_le_mul_of_nonneg_left hKH (by positivity)
    linarith [ht, hPge, hP8]
  have hS : W + 3 + ((2 * t + 1 : ℕ) : ℝ) ≤ 5 * (K ^ 3 * H ^ 2) := by
    have hcast : ((2 * t + 1 : ℕ) : ℝ) = 2 * (t : ℝ) + 1 := by
      push_cast; ring
    rw [hcast]
    linarith [hW, hP8, htterm]
  have hSnn : (0 : ℝ) ≤ W + 3 + ((2 * t + 1 : ℕ) : ℝ) := by
    have hcastnn : (0 : ℝ) ≤ ((2 * t + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [hW0, hcastnn]
  have hmul := mul_le_mul hU hS hSnn
    (show (0 : ℝ) ≤ K ^ 10 * H ^ 7 by positivity)
  have heq : (K ^ 10 * H ^ 7) * (5 * (K ^ 3 * H ^ 2)) =
      5 * K ^ 13 * H ^ 9 := by ring
  rw [heq] at hmul
  exact hmul

/-- **vol458_paper_budget.** COMP458 + paper budgets
`U≤k¹⁰H⁷`, `W=log(2/r)≤k³H²`, `t≤k²H` ⇒
`|X'| ≥ α·N·exp(-5k¹³H⁹)` — the (24) threshold scale. -/
theorem vol458_paper_budget {Γ D : Finset (AddChar G ℂ)} {t k : ℕ}
    {r α U : ℝ} {X' : Finset G} (hk : 2 ≤ k)
    (hr0 : 0 < r) (hr2 : r ≤ 2)
    (hrep : ∀ γ ∈ Γ, ∃ ξ ∈ D, ∃ j : ℕ, j ≤ 2 ^ (2 * t + 1) ∧
      ∀ x : G, γ x = (ξ x) ^ j)
    (hDcard : (D.card : ℝ) ≤ U) (hU0 : 0 ≤ U) (hα : 0 ≤ α)
    (hX' : α * ((bohrSet Γ r).card : ℝ) ≤ (X'.card : ℝ))
    (hUle : U ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7)
    (hWle : paperWidth458 r ≤ (k : ℝ) ^ 3 * (H442 k) ^ 2)
    (htle : (t : ℝ) ≤ (k : ℝ) ^ 2 * H442 k) :
    α * (Fintype.card G : ℝ) *
        Real.exp (-(5 * (k : ℝ) ^ 13 * (H442 k) ^ 9)) ≤
      (X'.card : ℝ) := by
  have hWnn : 0 ≤ paperWidth458 r := by
    unfold paperWidth458
    apply Real.log_nonneg
    rw [one_le_div hr0]
    exact hr2
  have hcost := paper_cost458 hk hUle hWle htle hU0 hWnn
  have hexp : Real.exp (-(5 * (k : ℝ) ^ 13 * (H442 k) ^ 9)) ≤
      Real.exp (-(U * (paperWidth458 r + 3 + ((2 * t + 1 : ℕ) : ℝ)))) :=
    Real.exp_le_exp.mpr (neg_le_neg hcost)
  calc α * (Fintype.card G : ℝ) *
          Real.exp (-(5 * (k : ℝ) ^ 13 * (H442 k) ^ 9))
      = α * ((Fintype.card G : ℝ) *
          Real.exp (-(5 * (k : ℝ) ^ 13 * (H442 k) ^ 9))) := by ring
    _ ≤ α * ((Fintype.card G : ℝ) *
          Real.exp (-(U * (paperWidth458 r + 3 +
            ((2 * t + 1 : ℕ) : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)) hα
    _ = α * (Fintype.card G : ℝ) *
          Real.exp (-(U * (paperWidth458 r + 3 +
            ((2 * t + 1 : ℕ) : ℝ)))) := by ring
    _ ≤ (X'.card : ℝ) :=
        vol458_min hr0 hr2 hrep hDcard hU0 hα hX'

/-! ## §5. Dissociated/Chang audit: wrong direction, weak bound -/

/-- `D ⊆ Γ` gives `B(Γ,ρ) ⊆ B(D,ρ)` — the reverse of the COMP458
datum. A generating subset alone never compresses by inclusion. -/
theorem bohr_mono_freq458 {Γ D : Finset (AddChar G ℂ)} (hDΓ : D ⊆ Γ)
    (ρ : ℝ) : bohrSet Γ ρ ⊆ bohrSet D ρ := by
  intro x hx
  rw [mem_bohrSet] at hx ⊢
  exact fun ξ hξ => hx ξ (hDΓ hξ)

/-- Maximal dissociated spanning `D ⊆ Γ`
(`Sub457Iter.exists_dissociated_span455`) + the reverse inclusion:
spanning/coefficient data absent, no `B(D,ρ')⊆B(Γ,ρ)` follows. -/
theorem dissociated_span_reverse458 (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    ∃ D : Finset (AddChar G ℂ), D ⊆ Γ ∧ DissociatedSet D ∧
      (∀ χ ∈ Γ, χ ∈ AddSubgroup.closure (↑D : Set (AddChar G ℂ))) ∧
      (D.card : ℝ) ≤ (Γ.card : ℝ) ∧ bohrSet Γ ρ ⊆ bohrSet D ρ := by
  obtain ⟨D, h1, h2, h3, h4⟩ := Sub457Iter.exists_dissociated_span455 Γ
  exact ⟨D, h1, h2, h3, h4, bohr_mono_freq458 h1 ρ⟩

/-- Chang upper bound in division form (from
`Sub457Iter.chang455`, i.e. Sub446 `chang_card_bound442` /
`BernsteinChang.card_mul_sq_le_two_mul_log_of_dissociated`):
`|σ|·η² ≤ 2·log(N/|A|)` ⇒ `|σ| ≤ 2·log(N/|A|)/η²`. -/
theorem chang_card_upper458 {A : Finset G} (hA : A.Nonempty)
    {σ : Finset (AddChar G ℂ)} (hdis : DissociatedSet σ)
    {η : ℝ} (hη : 0 < η)
    (hspec : ∀ γ ∈ σ, η ≤ ‖relCoeff264 A γ‖) :
    (σ.card : ℝ) ≤
      2 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) / η ^ 2 := by
  have h := Sub457Iter.chang455 hA hdis hη.le hspec
  rw [le_div_iff₀ (pow_pos hη 2)]
  linarith [h]

/-- **chang_rhs_exceeds458.** At gain scale `η² ≤ k⁻⁷` with
`log(N/|A|) ≥ H`, Chang's right-hand side exceeds `k³H²`:
`k³H² < 2·log(N/|A|)/η²` (factor `2k⁴/H`, using `H ≤ 2k`).
So the Chang estimate alone cannot yield a `k³H²` character
budget — unlike the paper, where `W=k³H²` is a log-radius bound
and `U` comes from the per-gain rank ledger, not from Chang. -/
theorem chang_rhs_exceeds458 {k : ℕ} (hk : 2 ≤ k) {η L : ℝ}
    (hη : 0 < η) (hη2 : η ^ 2 ≤ 1 / (k : ℝ) ^ 7)
    (hL : H442 k ≤ L) :
    (k : ℝ) ^ 3 * (H442 k) ^ 2 < 2 * L / η ^ 2 := by
  set K : ℝ := (k : ℝ) with hKdef
  set H : ℝ := H442 k with hHdef
  have hK2 : (2 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast hk
  have hKpos : (0 : ℝ) < K := by linarith
  have hHpos : 0 < H := H442_pos k
  have hH1 : (1 : ℝ) ≤ H := H442_ge_one k
  have hHle : H ≤ 2 * K := by
    have hlog : Real.log (2 * K) ≤ 2 * K - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    unfold H442 at *
    linarith [hlog]
  have hKlt4 : K < K ^ 4 := by
    have hK3gt : (1 : ℝ) < K ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK2 3
      norm_num at h
      linarith [h]
    calc K = K * 1 := by ring
      _ < K * K ^ 3 := mul_lt_mul_of_pos_left hK3gt hKpos
      _ = K ^ 4 := by ring
  have hHlt : H < 2 * K ^ 4 := by linarith [hHle, hKlt4, hKpos]
  have hstep1 : K ^ 3 * H ^ 2 < 2 * H * K ^ 7 := by
    have hfactor : (0 : ℝ) < K ^ 3 * H := by positivity
    have h := mul_lt_mul_of_pos_left hHlt hfactor
    have e1 : (K ^ 3 * H) * H = K ^ 3 * H ^ 2 := by ring
    have e2 : (K ^ 3 * H) * (2 * K ^ 4) = 2 * H * K ^ 7 := by ring
    rw [e1, e2] at h
    exact h
  have hinv : K ^ 7 ≤ (η ^ 2)⁻¹ := by
    have h := inv_anti₀ (pow_pos hη 2) hη2
    have hK7 : (0 : ℝ) < K ^ 7 := by positivity
    rw [inv_div] at h
    simpa using h
  have hLnn : (0 : ℝ) ≤ L := le_trans hHpos.le hL
  calc K ^ 3 * H ^ 2 < 2 * H * K ^ 7 := hstep1
    _ ≤ 2 * L * K ^ 7 := by
        have := mul_le_mul_of_nonneg_right hL (show (0:ℝ) ≤ 2 * K ^ 7 by positivity)
        linarith [this]
    _ ≤ 2 * L * (η ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by linarith [hLnn])
    _ = 2 * L / η ^ 2 := by rw [div_eq_mul_inv]

/-! ## §6. Deficit458: floor265 width × Row-saturated source budget -/

/-- Literal floor265 cumulation (`Sub457Iter.cum_log_inv455`):
paper width `W_nR = log(2/ρ_{nR}) ≥ nR` (for `nR ≥ 1`). -/
theorem paperWidth_ge_of_floor_steps458 {ρseq : ℕ → ℝ} {nR : ℕ}
    (hρpos : ∀ s, 0 < ρseq s) (hρ0 : ρseq 0 ≤ 2)
    (hlogstep : ∀ s, Real.log (ρseq s)⁻¹ + 2 ≤
      Real.log (ρseq (s + 1))⁻¹) (hnR1 : 1 ≤ nR) :
    (nR : ℝ) ≤ paperWidth458 (ρseq nR) := by
  have h2inv : (2 : ℝ)⁻¹ ≤ (ρseq 0)⁻¹ :=
    inv_anti₀ (hρpos 0) hρ0
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹) h2inv
  rw [Real.log_inv] at hlog
  have hw0 : (-1 : ℝ) ≤ Real.log (ρseq 0)⁻¹ := by
    have hlog2 := log_two_le_one442
    linarith [hlog, hlog2]
  have hcum := Sub457Iter.cum_log_inv455 hlogstep nR
  have hnR1R : (1 : ℝ) ≤ (nR : ℝ) := by exact_mod_cast hnR1
  have hge : (nR : ℝ) ≤ Real.log (ρseq nR)⁻¹ := by linarith [hcum, hw0, hnR1R]
  unfold paperWidth458
  have hsplit : Real.log (2 / ρseq nR) =
      Real.log 2 + Real.log (ρseq nR)⁻¹ := by
    rw [div_eq_mul_inv,
      Real.log_mul (by norm_num) (inv_ne_zero (hρpos nR).ne')]
  rw [hsplit]
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith [hge, hlog2nn]

/-- **deficit458 (scalar core).** If source budget saturates at
Row scale (`U ≥ A·k⁷·H`, `nR ≥ A·k⁷·H` — each Row step adds a
source) and paper width satisfies `W ≥ nR` (floor265, previous
theorem), with `A² > 4194304·C`, then `U·W > C·k¹³·H⁹`:
orbit compression alone does not meet the `(24)` threshold
under the literal recursion. Ratio `≈ (A²/C)·(k/H⁷)`. -/
theorem deficit458 {k : ℕ} (hk : 2 ≤ k) {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hA2 : 4194304 * C < A ^ 2)
    {Ufinal Wfinal : ℝ} {nR : ℕ}
    (hUge : A * (k : ℝ) ^ 7 * H442 k ≤ Ufinal)
    (hWge : (nR : ℝ) ≤ Wfinal)
    (hnR : A * (k : ℝ) ^ 7 * H442 k ≤ (nR : ℝ)) :
    C * (k : ℝ) ^ 13 * (H442 k) ^ 9 < Ufinal * Wfinal := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hHpos : (0 : ℝ) < H442 k := H442_pos k
  have hprod : (A * (k : ℝ) ^ 7 * H442 k) * (A * (k : ℝ) ^ 7 * H442 k) ≤
      Ufinal * Wfinal := by
    apply mul_le_mul hUge (le_trans hnR hWge)
    · positivity
    · exact le_trans (by positivity) hUge
  have hH7 : (H442 k) ^ 7 ≤ 4194304 * (k : ℝ) :=
    Sub457Iter.H442_pow7_le455 (by omega)
  have hkey : C * (H442 k) ^ 7 < A ^ 2 * (k : ℝ) := by
    calc C * (H442 k) ^ 7 ≤ C * (4194304 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hH7 hC
      _ = (4194304 * C) * (k : ℝ) := by ring
      _ < A ^ 2 * (k : ℝ) := mul_lt_mul_of_pos_right hA2 hkposR
  have hmul := mul_lt_mul_of_pos_right hkey
    (show (0 : ℝ) < (k : ℝ) ^ 13 * (H442 k) ^ 2 by positivity)
  have heqL : C * (k : ℝ) ^ 13 * (H442 k) ^ 9 =
      (C * (H442 k) ^ 7) * ((k : ℝ) ^ 13 * (H442 k) ^ 2) := by ring
  have heqR : (A * (k : ℝ) ^ 7 * H442 k) * (A * (k : ℝ) ^ 7 * H442 k) =
      (A ^ 2 * (k : ℝ)) * ((k : ℝ) ^ 13 * (H442 k) ^ 2) := by ring
  calc C * (k : ℝ) ^ 13 * (H442 k) ^ 9
      = (C * (H442 k) ^ 7) * ((k : ℝ) ^ 13 * (H442 k) ^ 2) := heqL
    _ < (A ^ 2 * (k : ℝ)) * ((k : ℝ) ^ 13 * (H442 k) ^ 2) := hmul
    _ = (A * (k : ℝ) ^ 7 * H442 k) * (A * (k : ℝ) ^ 7 * H442 k) := heqR.symm
    _ ≤ Ufinal * Wfinal := hprod

/-- **deficit458_of_floor458.** Combined form: floor265 steps
(`hlogstep`) + Row-saturated source budget (`hUge`, `hnR`) ⇒
`U·W_{nR} > C·k¹³·H⁹` at `W_{nR}=log(2/ρ_{nR})`. -/
theorem deficit458_of_floor458 {k : ℕ} (hk : 2 ≤ k) {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hA2 : 4194304 * C < A ^ 2)
    {ρseq : ℕ → ℝ} {Ufinal : ℝ} {nR : ℕ}
    (hρpos : ∀ s, 0 < ρseq s) (hρ0 : ρseq 0 ≤ 2)
    (hlogstep : ∀ s, Real.log (ρseq s)⁻¹ + 2 ≤
      Real.log (ρseq (s + 1))⁻¹)
    (hUge : A * (k : ℝ) ^ 7 * H442 k ≤ Ufinal)
    (hnR : A * (k : ℝ) ^ 7 * H442 k ≤ (nR : ℝ))
    (hnR1 : 1 ≤ nR) :
    C * (k : ℝ) ^ 13 * (H442 k) ^ 9 <
      Ufinal * paperWidth458 (ρseq nR) :=
  deficit458 hk hC hA hA2 hUge
    (paperWidth_ge_of_floor_steps458 hρpos hρ0 hlogstep hnR1) hnR

#print axioms norm_pow_sub_one_le458
#print axioms comp458
#print axioms vol458
#print axioms vol458_min
#print axioms paper_cost458
#print axioms vol458_paper_budget
#print axioms chang_card_upper458
#print axioms chang_rhs_exceeds458
#print axioms paperWidth_ge_of_floor_steps458
#print axioms deficit458_of_floor458

end

end Erdos787Analytic.Sub459Width
