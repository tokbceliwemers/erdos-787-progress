import Erdos787Analytic.Sub419CoreS
import Erdos787Analytic.Sub421AvgPair1
import Erdos787Analytic.Sub215FourierPair
import Erdos787Analytic.Sub218SignedMain
import Erdos787Analytic.Sub219ModelSq

/-!
# Sub422 (scratch): the `B_{1,ψ}` decay idea audited — exact B1 identity,
# deviation bound, and the `Inside422` route at `r = 1` (fails: vacuous)

Scratch only: `C:\Temp\opencode\sub422_decay.lean`. No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub422_decay.lean` from `proofs\analytic`.
No `lake build`, no `sorry`.

## Verbatim normalizations (copied from in-tree defs; audited first)

* `fourierCoeff f ψ = (Fintype.card G : ℂ)⁻¹ ∑ x, f x * conj (ψ x)`
  (FiniteFourier:24), `ind215 T x = if x ∈ T then 1 else 0` (Sub215:75).
  Hence `Ê_T(ψ) = N⁻¹∑_{a∈T}conj(ψ a)`, `‖∑_{a∈T}ψ a‖ = N‖Ê_T(ψ)‖`
  (`fourierCoeff_ind215_422`, `sum_mem_char_eq` Sub215:120).
* `B_{r,ψ}` of the assignment is `specB215`
  (Sub215:372-376): `= ∑_{y∈good_r} |Ê_y(ψ)|²/|E_y|`, `E_y =
  extSet38 S r y`. (Sub219's `B` bound is `specB219_le_A219_div219`:
  `B ≤ A_r(ψ)/τ(r)` outside `closure(D)` — not a separate `B219` def.)
* `InsideAbs419` (Sub419CoreS:308-312, imported verbatim):
  `N²·∑_{ψ∈(mainSet215 D).filter(≠0)} ‖Ŝ(ψ+ψ)‖·B_{r,ψ}`,
  `mainSet215 D = {ψ : ψ+ψ ∈ closure(D)}` (Sub215:922-925),
  allowance `(1/4)·α·τ(r)·#good_r`, `α = |S|/N`, crude bound
  `|S|·#good_r` exceeding allowance by `4N/τ(r)` (`crude_loss419`).
* `D219`: `η² ≤ term219 S τ₁ K r` with
  `term219 = τ(r)³·#good_r/(16(r+1)N²|S|^{r+1})` (Sub219:740-744;
  `term219_one422` at `r=1`: `τ₁³#good₁/(32N²|S|²)`),
  `Spec_η ⊆ closure(D)` in density normalization
  (`‖Ŝ(χ)‖ = α‖μ̂(χ)‖`, Sub215 `norm_fourierCoeff_ind215_eq`).

## Corrections to the assignment's decay premises (all formalized below)

1. **Counting is `ρ(d)`, not `|S|`.** `#{（s,s')∈S² : s−s'=d} = ρ_S(d)`
   (`rho422`), `ρ_S(0)=|S|`, `ρ_S(d)≤|S|`, `∑_d ρ_S(d)=|S|²`
   (`sum_rho422`); if `ρ_S(d)=|S|` for all `d` then `N=|S|`
   (`rho422_not_all_eq_card`). The grouping identity is
   `∑_{s,s'}ψ(2s−2s')R_S(2s−2s') = ∑_d ψ(2d)R_S(2d)ρ_S(d)`
   (`R422_group422`), **not** `|S|·∑_d…`.
2. **Wrong target factor.** `∑_d (2ψ)(d)·R_S(2d) = (∑_{a∈S}ψ a)²`
   (`sum_R422_char422`): the `R`-replacement produces `Ŝ_un(ψ)²`
   (square, at `ψ`), not `|Ŝ(2ψ)|²`. The exact main term with
   `|Ŝ(2ψ)|²` comes from the *constant* replacement `N_{ss'} ↦ |S|`:
   `∑_{s,s'}ψ(2s−2s')·|S| = |S|·N²‖Ŝ(2ψ)‖²` (`mainTerm422_eq`).
3. **Exact B1 identity + deviation** (`B1sum422_mul_eq`,
   `dev422`, `B1sum422_eq_main_add_dev`): with
   `E_z = {a∈S : z+a∈2S}` (`fibre1422`, `r=1` fibre),
   `N_{ss'} = #{z∈S : 2s−z∈S ∧ 2s'−z∈S}` (`N422`),
   `∑_{z∈S}|Ê_z(ψ)|² = |S|‖Ŝ(2ψ)‖² + N⁻²·dev422(ψ)` where
   `dev422 = ∑_{s,s'}ψ(2s−2s')(N_{ss'}−|S|)`, and
   `‖dev422‖ ≤ ∑_{s,s'}(|S|−N_{ss'}) = |S|³ − ∑_{z∈S}|E_z|² ≤ |S|³`
   (`dev422_norm_le`, `devSum422_eq`, `devAbs422_le`). Hence
   `B1sum422 ≤ |S|‖Ŝ(2ψ)‖² + |S|³/N²` (`B1sum422_le_decay`) — but this
   is **vacuous**: `B1sum422 ≤ |S|³/N²` already trivially
   (`B1sum422_le_trivial`), and the decay RHS `≥` trivial bound
   (`decay422_vacuous`). Numerics (`sub422_numeric.py`):
   `N=7,S={0,4},ψ=χ₄`: `∑_un|Ê_z|²=2 > |S||Ŝ_un(2ψ)|²≈0.396`
   (decay without deviation is false; cf. Sub421 pointwise failure);
   interval `N=101,|S|=10`: `∑(|S|−N_{ss'})=750` of `|S|³=1000`
   (deviation is `Θ(|S|³)`, no decay). The signed deviation does not
   have a sign either (interval: `dev<0`, main term overestimates).
4. **`r=1` only.** The assignment's recursion
   `∑ψ(a−b)|W_{ab}|^r ≤ (max|W|)^{r−1}B_{1,ψ}` is not proved (and as
   stated `∑_{a,b}ψ(a−b)|W_{ab}|` is the `r=1` sum
   `∑_z|Ê_z(ψ)|²` only after the `N_{ss'}` reindexing of §3; no
   in-tree `|W|^r` recursion exists). All decay statements here are
   at `r=1`, via `specB215 S τ₁ K 1 ψ ≤ B1sum422/τ₁`
   (`specB215_one_le_decay422`).

## `Inside422` attempt at `r = 1` (§8) and its formalized failure

Split `InsideAbs419` (any `r`, identity) into `SpecPart422` part
(`2ψ∈Spec_η`, i.e. `η ≤ ‖μ̂(2ψ)‖`) and outside-Spec part
(`‖Ŝ(2ψ)‖ ≤ αη`) (`insideAbs419_split422`). Outside-Spec is
**unconditional** via §3 decay + Cauchy–Schwarz
`∑_{out}‖Ŝ(2ψ)‖ ≤ √|S|` + doubling Parseval:
`N²∑_{out}‖Ŝ‖B_{1,ψ} ≤ outBound422 = |S|³/(2τ₁) + |S|³√|S|/τ₁`
(`outSpec422_le`). Hence `InsideAbs419 ≤ allowance` modulo exactly
`SpecPart422` (`insideAbs419_one_le_allowance422_of_specPart422`).
**But the route fails**: `outBound422 > allowance` always
(`allowance1422_lt_outBound422`, given `τ₁≤|S|`, `0<|S|≤N`), so
`SpecPart422` (which requires the spectrum part `≤ allowance −
outBound422 < 0`) is **impossible** (`specPart422_impossible422`).
The `η`-route bound `(|S|³η+|S|⁴η)/τ₁` obtained from
`‖Ŝ‖≤αη` + `η²≤term219(1)` also does not imply `≤ allowance`
(abstract countermodel `eta_route_bound_not_le_allowance422`:
`s=100,N=10000,τ=1,g=100,η=1/600000`). So the `B1`-decay idea, at the
provable deviation scale `|S|³`, cannot close `Inside419`: the
remaining input is genuinely the signed/deviation hypothesis
`Dev422` (= `SpecPart422` above), not decay in `|Ŝ(2ψ)|`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub219ModelSq
open Erdos787Analytic.Sub419CoreS
open Erdos787Analytic.Sub421AvgPair1
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub423Decay

set_option maxRecDepth 8192

/-! ## §1. Definitions: `r = 1` fibre, `N_{ss'}`, `R_S`, `ρ_S`, deviation -/

/-- Level-1 fibre at `z`: `E_z = extSet38 S 1 (const z) = {a∈S : z+a∈2S}`. -/
noncomputable def fibre1422 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (z : ZMod N) :
    Finset (ZMod N) :=
  Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)

theorem mem_fibre1422 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {z a : ZMod N} :
    a ∈ fibre1422 S z ↔ a ∈ S ∧ z + a ∈ Sub38ExtensionEnergy.twoS38 S :=
  extSet38_one419

/-- Unweighted level-1 second moment over `z∈S`:
`B1sum422 S ψ = ∑_{z∈S} ‖Ê_z(ψ)‖²` (normalized `Ê`). -/
noncomputable def B1sum422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) : ℝ :=
  ∑ z ∈ S, ‖fourierCoeff (ind215 (fibre1422 S z)) ψ‖ ^ 2

/-- `N_{ss'} = #{z∈S : 2s−z∈S ∧ 2s'−z∈S}` (with `2s = s+s`). -/
def N422 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (s s' : ZMod N) : ℕ :=
  (S.filter (fun z => s + s - z ∈ S ∧ s' + s' - z ∈ S)).card

/-- Assignment's `r_S(t) = #{z∈S : t−z∈S}`. -/
def R422 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (t : ZMod N) : ℕ :=
  (S.filter (fun z => t - z ∈ S)).card

/-- Autocorrelation `ρ_S(d) = #{(s,s')∈S² : s−s'=d}`. -/
def rho422 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (d : ZMod N) : ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 - p.2 = d)).card

/-- Signed deviation: `∑_{s,s'} ψ(2s−2s')·(N_{ss'}−|S|)`. -/
noncomputable def dev422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) : ℂ :=
  ∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s'))
    * (((N422 S s s' : ℕ) : ℂ) - ((S.card : ℕ) : ℂ))

/-! ## §2. Elementary helpers: characters, `2S` membership, reindexing -/

/-- `ψ(x)·conj(ψ(y)) = ψ(x−y)` (pattern of FiniteFourier `sum_char_mul_conj`). -/
theorem char422_mul_conj {N : ℕ} [NeZero N] (ψ : AddChar (ZMod N) ℂ) (x y : ZMod N) :
    ψ x * (starRingEnd ℂ) (ψ y) = ψ (x - y) := by
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]

/-- Normalized indicator coefficient as a character sum over the set. -/
theorem fourierCoeff_ind215_422 {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    fourierCoeff (ind215 T) ψ
      = ((N : ℂ))⁻¹ * ∑ a ∈ T, (starRingEnd ℂ) (ψ a) := by
  classical
  unfold fourierCoeff
  rw [ZMod.card N]
  congr 1
  have hterm : ∀ x : ZMod N, ind215 T x * (starRingEnd ℂ) (ψ x)
      = if x ∈ T then (starRingEnd ℂ) (ψ x) else 0 := by
    intro x
    by_cases hx : x ∈ T <;> simp [ind215, hx]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite_mem,
    Finset.univ_inter]

/-- Conjugate indicator coefficient. -/
theorem conj_fourierCoeff_ind215_422 {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    (starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)
      = ((N : ℂ))⁻¹ * ∑ a ∈ T, ψ a := by
  rw [fourierCoeff_ind215_422]
  simp [map_mul, map_sum]

/-- For odd `N`, `s+s ∈ 2S ↔ s ∈ S` (doubling injective). -/
theorem mem_twoS422 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    (s : ZMod N) :
    s + s ∈ Sub38ExtensionEnergy.twoS38 S ↔ s ∈ S := by
  classical
  simp only [Sub38ExtensionEnergy.twoS38, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, h⟩
    have hts : t = s := injective_add_self_of_odd hNodd h
    rwa [hts] at ht
  · intro hs
    exact ⟨s, hs, rfl⟩

/-- Shifted fibres under `s ↦ s+s−z`: membership characterization. -/
theorem mem_fibre1422_shift {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (z s : ZMod N) :
    (s + s - z ∈ fibre1422 S z) ↔ (s ∈ S ∧ s + s - z ∈ S) := by
  classical
  rw [mem_fibre1422]
  have hz : z + (s + s - z) = s + s := by abel
  rw [hz, mem_twoS422 hNodd S s]
  exact and_comm

/-- The reindexing equivalence `s ↦ s+s−z` on `ZMod N` (odd `N`). -/
noncomputable def equiv422 {N : ℕ} [NeZero N] (hNodd : Odd N) (z : ZMod N) :
    ZMod N ≃ ZMod N :=
  Equiv.ofBijective (fun s => s + s - z) (by
    have hinj : Function.Injective (fun s : ZMod N => s + s - z) := by
      intro a b hab
      have h2 : a + a = b + b := by
        have h3 := congrArg (· + z) hab
        simpa using h3
      exact injective_add_self_of_odd hNodd h2
    exact hinj.bijective_of_finite)

theorem equiv422_apply {N : ℕ} [NeZero N] (hNodd : Odd N) (z s : ZMod N) :
    equiv422 hNodd z s = s + s - z := rfl

/-- **Fibre reindexing**: `∑_{a∈E_z} F(a) = ∑_{s∈S} [2s−z∈S]·F(2s−z)`. -/
theorem sum_fibre1422 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    (z : ZMod N) (F : ZMod N → ℂ) :
    (∑ a ∈ fibre1422 S z, F a)
      = ∑ s ∈ S, (if s + s - z ∈ S then F (s + s - z) else 0) := by
  classical
  calc (∑ a ∈ fibre1422 S z, F a)
      = ∑ a : ZMod N, ind215 (fibre1422 S z) a * F a := by
        have hterm : ∀ a : ZMod N, ind215 (fibre1422 S z) a * F a
            = if a ∈ fibre1422 S z then F a else 0 := by
          intro a
          by_cases ha : a ∈ fibre1422 S z <;> simp [ind215, ha]
        rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_ite_mem,
          Finset.univ_inter]
    _ = ∑ s : ZMod N, ind215 (fibre1422 S z) (s + s - z) * F (s + s - z) := by
        simpa [equiv422_apply] using
          (Equiv.sum_comp (equiv422 hNodd z)
            (fun a => ind215 (fibre1422 S z) a * F a)).symm
    _ = ∑ s : ZMod N, ind215 S s
          * (if s + s - z ∈ S then F (s + s - z) else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [ind215_apply, mem_fibre1422_shift hNodd S z s]
        by_cases hs : s ∈ S <;> by_cases hc : s + s - z ∈ S <;> simp [hs, hc]
    _ = ∑ s ∈ S, (if s + s - z ∈ S then F (s + s - z) else 0) := by
        have hterm : ∀ s : ZMod N, ind215 S s
            * (if s + s - z ∈ S then F (s + s - z) else 0)
            = if s ∈ S then (if s + s - z ∈ S then F (s + s - z) else 0) else 0 := by
          intro s
          by_cases hs : s ∈ S <;> simp [ind215_apply, hs]
        rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_ite_mem,
          Finset.univ_inter]

/-! ## §3. The exact B1 identity and the constant-replacement main term -/

/-- Per-fibre norm identity: `N²‖Ê_T(ψ)‖² = (∑_{a∈T}ψa)(∑_{b∈T}conj(ψb))`. -/
theorem norm_sq_fourier_fibre422 {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    ((‖fourierCoeff (ind215 T) ψ‖ ^ 2 : ℝ) : ℂ) * (N : ℂ) ^ 2
      = (∑ a ∈ T, ψ a) * (∑ b ∈ T, (starRingEnd ℂ) (ψ b)) := by
  classical
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hnorm : ((‖fourierCoeff (ind215 T) ψ‖ ^ 2 : ℝ) : ℂ)
      = fourierCoeff (ind215 T) ψ
        * (starRingEnd ℂ) (fourierCoeff (ind215 T) ψ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [hnorm, conj_fourierCoeff_ind215_422, fourierCoeff_ind215_422]
  field_simp

/-- Per-fibre product expansion in `s,s'` coordinates. -/
theorem fibre_prod422 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    (z : ZMod N) (ψ : AddChar (ZMod N) ℂ) :
    (∑ a ∈ fibre1422 S z, ψ a)
        * (∑ b ∈ fibre1422 S z, (starRingEnd ℂ) (ψ b))
      = ∑ s ∈ S, ∑ s' ∈ S,
          (if s + s - z ∈ S ∧ s' + s' - z ∈ S
            then ψ ((s + s) - (s' + s')) else 0) := by
  classical
  rw [sum_fibre1422 hNodd S z ψ,
    sum_fibre1422 hNodd S z (fun b => (starRingEnd ℂ) (ψ b)),
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro s' _
  by_cases hs : s + s - z ∈ S <;> by_cases hs' : s' + s' - z ∈ S
  · rw [if_pos hs, if_pos hs', if_pos ⟨hs, hs'⟩, char422_mul_conj,
      show (s + s - z) - (s' + s' - z) = (s + s) - (s' + s') by abel]
  · rw [if_neg hs', if_pos hs, if_neg (fun h => hs' h.2)]
    exact mul_zero _
  · rw [if_neg hs, if_pos hs', if_neg (fun h => hs h.1)]
    exact zero_mul _
  · rw [if_neg hs, if_neg hs', if_neg (fun h => hs h.1)]
    exact zero_mul _

/-- **B1 identity** (normalized): `N²·∑_{z∈S}|Ê_z(ψ)|² =
∑_{s,s'}ψ(2s−2s')·N_{ss'}`. -/
theorem B1sum422_mul_eq {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    ((B1sum422 S ψ : ℝ) : ℂ) * (N : ℂ) ^ 2
      = ∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s'))
          * (((N422 S s s' : ℕ)) : ℂ) := by
  classical
  have hper : ∀ z ∈ S,
      ((‖fourierCoeff (ind215 (fibre1422 S z)) ψ‖ ^ 2 : ℝ) : ℂ) * (N : ℂ) ^ 2
        = ∑ s ∈ S, ∑ s' ∈ S,
            (if s + s - z ∈ S ∧ s' + s' - z ∈ S
              then ψ ((s + s) - (s' + s')) else 0) := by
    intro z _
    rw [norm_sq_fourier_fibre422 (fibre1422 S z) ψ]
    exact fibre_prod422 hNodd S z ψ
  calc ((B1sum422 S ψ : ℝ) : ℂ) * (N : ℂ) ^ 2
      = ∑ z ∈ S, ((‖fourierCoeff (ind215 (fibre1422 S z)) ψ‖ ^ 2 : ℝ) : ℂ)
          * (N : ℂ) ^ 2 := by
        unfold B1sum422
        rw [Complex.ofReal_sum, Finset.sum_mul]
    _ = ∑ z ∈ S, ∑ s ∈ S, ∑ s' ∈ S,
          (if s + s - z ∈ S ∧ s' + s' - z ∈ S
            then ψ ((s + s) - (s' + s')) else 0) :=
        Finset.sum_congr rfl hper
    _ = ∑ s ∈ S, ∑ s' ∈ S, ∑ z ∈ S,
          (if s + s - z ∈ S ∧ s' + s' - z ∈ S
            then ψ ((s + s) - (s' + s')) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        exact Finset.sum_comm
    _ = ∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s'))
          * (((N422 S s s' : ℕ)) : ℂ) := by
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro s' _
        have hflt : (∑ z ∈ S,
              (if s + s - z ∈ S ∧ s' + s' - z ∈ S
                then ψ ((s + s) - (s' + s')) else 0))
            = ∑ z ∈ S.filter (fun z => s + s - z ∈ S ∧ s' + s' - z ∈ S),
                ψ ((s + s) - (s' + s')) :=
          (Finset.sum_filter (fun z => s + s - z ∈ S ∧ s' + s' - z ∈ S)
            (fun _ => ψ ((s + s) - (s' + s')))).symm
        rw [hflt, Finset.sum_const, nsmul_eq_mul]
        unfold N422
        exact mul_comm _ _

/-- `∑_{s,s'}ψ(2s−2s') = (∑_s(2ψ)s)(∑_{s'}conj((2ψ)s'))`. -/
theorem sum_char_diff422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    (∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s')))
      = (∑ s ∈ S, (ψ + ψ) s)
        * (∑ s' ∈ S, (starRingEnd ℂ) ((ψ + ψ) s')) := by
  classical
  have h1 : ∀ x : ZMod N, (ψ + ψ) x = ψ (x + x) := by
    intro x
    rw [AddChar.add_apply, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro s' _
  rw [h1 s, h1 s', char422_mul_conj]

/-- **Main term (exact factor)**: constant replacement `|S|` gives
`|S|·N²‖Ŝ(2ψ)‖²` — cf. audit item 2. -/
theorem mainTerm422_eq {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    (∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s'))) * ((S.card : ℕ) : ℂ)
      = ((S.card : ℕ) : ℂ) * (N : ℂ) ^ 2
          * ((‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hC := sum_mem_char_eq S (ψ + ψ)
  have hconjC : (∑ s' ∈ S, (starRingEnd ℂ) ((ψ + ψ) s'))
      = (starRingEnd ℂ) (∑ s' ∈ S, (ψ + ψ) s') :=
    (map_sum (starRingEnd ℂ) (fun s' => (ψ + ψ) s') S).symm
  rw [sum_char_diff422, hconjC, hC]
  have hconj2 : (starRingEnd ℂ)
        (((N : ℂ)) * (starRingEnd ℂ) (fourierCoeff (ind215 S) (ψ + ψ)))
      = ((N : ℂ)) * fourierCoeff (ind215 S) (ψ + ψ) := by simp
  rw [hconj2, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

/-- **B1 = main + deviation** (exact, complex). -/
theorem B1sum422_eq_main_add_dev {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (ψ : AddChar (ZMod N) ℂ) :
    ((B1sum422 S ψ : ℝ) : ℂ) * (N : ℂ) ^ 2
      = ((S.card : ℕ) : ℂ) * (N : ℂ) ^ 2
          * ((‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 : ℝ) : ℂ)
        + dev422 S ψ := by
  classical
  rw [B1sum422_mul_eq hNodd S ψ]
  have hsplit : (∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s'))
        * (((N422 S s s' : ℕ)) : ℂ))
      = (∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s'))
          * (((S.card : ℕ)) : ℂ)) + dev422 S ψ := by
    calc (∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s'))
          * (((N422 S s s' : ℕ)) : ℂ))
        = ∑ s ∈ S, ∑ s' ∈ S, (ψ ((s + s) - (s' + s'))
            * (((S.card : ℕ)) : ℂ)
            + ψ ((s + s) - (s' + s'))
              * ((((N422 S s s' : ℕ)) : ℂ) - (((S.card : ℕ)) : ℂ))) := by
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro s' _
          ring
      _ = (∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s'))
            * (((S.card : ℕ)) : ℂ)) + dev422 S ψ := by
          unfold dev422
          simp_rw [Finset.sum_add_distrib]
  rw [hsplit]
  congr 1
  have hmul : (∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s'))
        * (((S.card : ℕ)) : ℂ))
      = (∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s'))) * (((S.card : ℕ)) : ℂ) := by
    simp_rw [Finset.sum_mul]
  rw [hmul, mainTerm422_eq]

/-! ## §4. Deviation bound, decay bound, and its vacuity -/

theorem N422_le_card422 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (s s' : ZMod N) :
    N422 S s s' ≤ S.card := by
  unfold N422
  exact Finset.card_filter_le _ _

/-- `‖dev422‖ ≤ ∑_{s,s'}(|S|−N_{ss'})`. -/
theorem dev422_norm_le {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    ‖dev422 S ψ‖
      ≤ ∑ s ∈ S, ∑ s' ∈ S, ((S.card : ℝ) - ((N422 S s s' : ℕ) : ℝ)) := by
  classical
  unfold dev422
  refine le_trans (norm_sum_le _ _) ?_
  apply Finset.sum_le_sum
  intro s _
  refine le_trans (norm_sum_le _ _) ?_
  apply Finset.sum_le_sum
  intro s' _
  rw [norm_mul, AddChar.norm_apply, one_mul]
  have hle : (((N422 S s s' : ℕ)) : ℝ) ≤ ((S.card : ℕ) : ℝ) := by
    exact_mod_cast N422_le_card422 S s s'
  have hcast : (((N422 S s s' : ℕ)) : ℂ) - (((S.card : ℕ)) : ℂ)
      = ((((N422 S s s' : ℕ) : ℝ) - ((S.card : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hle)]
  exact le_of_eq (neg_sub _ _)

/-- Absolute deviation sum `≤ |S|³` (no decay). -/
theorem devAbs422_le {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (∑ s ∈ S, ∑ s' ∈ S, ((S.card : ℝ) - (((N422 S s s' : ℕ)) : ℝ)))
      ≤ (S.card : ℝ) ^ 3 := by
  classical
  calc (∑ s ∈ S, ∑ s' ∈ S, ((S.card : ℝ) - (((N422 S s s' : ℕ)) : ℝ)))
      ≤ ∑ _s ∈ S, (S.card : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro s _
        calc (∑ s' ∈ S, ((S.card : ℝ) - (((N422 S s s' : ℕ)) : ℝ)))
            ≤ ∑ _s' ∈ S, (S.card : ℝ) :=
              Finset.sum_le_sum (fun s' _ =>
                sub_le_self _ (Nat.cast_nonneg _))
          _ = (S.card : ℝ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, pow_two]
    _ = (S.card : ℝ) ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Decay bound** (exact form): `B1sum ≤ |S|‖Ŝ(2ψ)‖² + |S|³/N²`. -/
theorem B1sum422_le_decay {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (ψ : AddChar (ZMod N) ℂ) :
    B1sum422 S ψ
      ≤ (S.card : ℝ) * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2
        + (S.card : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hNpos 2
  have hN2ne : ((N : ℝ) ^ 2) ≠ 0 := hN2pos.ne'
  have hEq := B1sum422_eq_main_add_dev hNodd S ψ
  have hre := congrArg Complex.re hEq
  have hL : ((B1sum422 S ψ : ℝ) : ℂ) * (N : ℂ) ^ 2
      = ((((N : ℝ) ^ 2) * B1sum422 S ψ : ℝ) : ℂ) := by
    push_cast
    ring
  have hR1 : ((S.card : ℕ) : ℂ) * (N : ℂ) ^ 2
        * ((‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 : ℝ) : ℂ)
      = ((((N : ℝ) ^ 2)
          * ((S.card : ℝ)
            * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hL, hR1, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at hre
  have hdevre : (dev422 S ψ).re ≤ (S.card : ℝ) ^ 3 :=
    le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
      (le_trans (dev422_norm_le S ψ) (devAbs422_le S))
  refine le_of_mul_le_mul_left ?_ hN2pos
  rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hN2ne]
  linarith [hre, hdevre]

/-- Trivial bound `B1sum ≤ |S|³/N²` (each `‖Ê_z‖ ≤ |S|/N`). -/
theorem B1sum422_le_trivial {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    B1sum422 S ψ ≤ (S.card : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hterm : ∀ z ∈ S,
      ‖fourierCoeff (ind215 (fibre1422 S z)) ψ‖ ^ 2
        ≤ (((S.card : ℝ) / (N : ℝ)) ^ 2) := by
    intro z _
    have hle1 := norm_fourierCoeff_ind215_le217 (fibre1422 S z) ψ
    have hle2 : ((fibre1422 S z).card : ℝ) / (N : ℝ)
        ≤ ((S.card : ℝ) / (N : ℝ)) :=
      (div_le_div_iff_of_pos_right hNpos).mpr (by
        exact_mod_cast Finset.card_le_card
          (Sub38ExtensionEnergy.extSet38_subset S 1 (fun _ => z)))
    exact pow_le_pow_left₀ (norm_nonneg _) (le_trans hle1 hle2) 2
  calc B1sum422 S ψ
      = ∑ z ∈ S, ‖fourierCoeff (ind215 (fibre1422 S z)) ψ‖ ^ 2 := rfl
    _ ≤ ∑ _z ∈ S, (((S.card : ℝ) / (N : ℝ)) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (S.card : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp

/-- **Vacuity**: the decay RHS is `≥` the trivial bound, so
`B1sum422_le_decay` gives nothing beyond `B1sum422_le_trivial`. -/
theorem decay422_vacuous {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    (S.card : ℝ) ^ 3 / (N : ℝ) ^ 2
      ≤ (S.card : ℝ) * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2
        + (S.card : ℝ) ^ 3 / (N : ℝ) ^ 2 :=
  le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-! ## §5. Deviation sum identity: `∑(|S|−N) = |S|³ − ∑_z|E_z|²` -/

/-- `#{s∈S : 2s−z∈S} = |E_z|` (reindexing, ℕ counting). -/
theorem filter_card_eq_fibre422 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (z : ZMod N) :
    (S.filter (fun s => s + s - z ∈ S)).card = (fibre1422 S z).card := by
  classical
  calc (S.filter (fun s => s + s - z ∈ S)).card
      = ∑ s ∈ S, (if s + s - z ∈ S then (1 : ℕ) else 0) :=
        Finset.card_filter _ _
    _ = ∑ s : ZMod N, (if s + s - z ∈ fibre1422 S z then (1 : ℕ) else 0) := by
        have h1 : (∑ s ∈ S, (if s + s - z ∈ S then (1 : ℕ) else 0))
            = ∑ s : ZMod N,
                (if s ∈ S then (if s + s - z ∈ S then (1 : ℕ) else 0) else 0) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : s ∈ S <;> by_cases hc : s + s - z ∈ S <;>
          simp [hs, hc, mem_fibre1422_shift hNodd S z s]
    _ = ∑ a : ZMod N, (if a ∈ fibre1422 S z then (1 : ℕ) else 0) := by
        exact Equiv.sum_comp (equiv422 hNodd z)
          (fun a => if a ∈ fibre1422 S z then (1 : ℕ) else 0)
    _ = (fibre1422 S z).card := by
        rw [← Finset.card_filter]
        congr 1
        ext a
        simp

/-- `∑_{s,s'} N_{ss'} = ∑_{z∈S}|E_z|²`. -/
theorem sum_N422_eq {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) :
    (∑ s ∈ S, ∑ s' ∈ S, (((N422 S s s' : ℕ)) : ℝ))
      = ∑ z ∈ S, (((fibre1422 S z).card : ℕ) : ℝ) ^ 2 := by
  classical
  have hNcast : ∀ s s' : ZMod N, (((N422 S s s' : ℕ)) : ℝ)
      = ∑ z ∈ S, (if s + s - z ∈ S ∧ s' + s' - z ∈ S then (1 : ℝ) else 0) := by
    intro s s'
    unfold N422
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : s + s - z ∈ S ∧ s' + s' - z ∈ S <;> simp [hz]
  calc (∑ s ∈ S, ∑ s' ∈ S, (((N422 S s s' : ℕ)) : ℝ))
      = ∑ s ∈ S, ∑ s' ∈ S, ∑ z ∈ S,
          (if s + s - z ∈ S ∧ s' + s' - z ∈ S then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun s _ =>
          Finset.sum_congr rfl (fun s' _ => hNcast s s'))
    _ = ∑ s ∈ S, ∑ z ∈ S, ∑ s' ∈ S,
          (if s + s - z ∈ S ∧ s' + s' - z ∈ S then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
    _ = ∑ z ∈ S, ∑ s ∈ S, ∑ s' ∈ S,
          (if s + s - z ∈ S ∧ s' + s' - z ∈ S then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ z ∈ S, (((fibre1422 S z).card : ℕ) : ℝ) ^ 2 := by
        apply Finset.sum_congr rfl
        intro z _
        have hterm : ∀ s s' : ZMod N,
            (if s + s - z ∈ S ∧ s' + s' - z ∈ S then (1 : ℝ) else 0)
              = (if s + s - z ∈ S then (1 : ℝ) else 0)
                * (if s' + s' - z ∈ S then (1 : ℝ) else 0) := by
          intro s s'
          by_cases hs : s + s - z ∈ S <;> by_cases hs' : s' + s' - z ∈ S <;>
            simp [hs, hs']
        have hf : (∑ s ∈ S, (if s + s - z ∈ S then (1 : ℝ) else 0))
            = (((fibre1422 S z).card : ℕ) : ℝ) := by
          have hcc := congrArg (Nat.cast (R := ℝ))
            (filter_card_eq_fibre422 hNodd S z)
          rw [Finset.card_filter] at hcc
          push_cast at hcc
          rw [← hcc]
        rw [Finset.sum_congr rfl (fun s _ =>
              Finset.sum_congr rfl (fun s' _ => hterm s s')),
          ← Finset.sum_mul_sum, hf, pow_two]

/-- **Deviation-sum identity**: `∑_{s,s'}(|S|−N_{ss'}) =
|S|³ − ∑_{z∈S}|E_z|²`. For interval-like `S` the RHS is `Θ(|S|³)`
(`∑|E_z|² ≈ α²|S|³`): the absolute deviation does not decay. -/
theorem devSum422_eq {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) :
    (∑ s ∈ S, ∑ s' ∈ S, ((S.card : ℝ) - (((N422 S s s' : ℕ)) : ℝ)))
      = (S.card : ℝ) ^ 3
        - ∑ z ∈ S, (((fibre1422 S z).card : ℕ) : ℝ) ^ 2 := by
  classical
  have hcard3 : (∑ s ∈ S, ∑ _s' ∈ S, (S.card : ℝ)) = (S.card : ℝ) ^ 3 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [Finset.sum_sub_distrib]
  rw [hcard3, sum_N422_eq hNodd S]

/-! ## §6. `R_S`/`ρ_S` audit: grouping, counting, exact factor -/

/-- `ρ_S(0) = |S|`. -/
theorem rho422_zero {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    rho422 S 0 = S.card := by
  classical
  unfold rho422
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq hpq
    have hp0 : p.1 - p.2 = 0 := (Finset.mem_filter.mp hp).2
    have hq0 : q.1 - q.2 = 0 := (Finset.mem_filter.mp hq).2
    have hp2 : p.2 = p.1 := (sub_eq_zero.mp hp0).symm
    have hq2 : q.2 = q.1 := (sub_eq_zero.mp hq0).symm
    exact Prod.ext hpq (hp2.trans (hpq.trans hq2.symm))
  · intro s hs
    exact ⟨(s, s), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hs, hs⟩, by simp⟩, rfl⟩

/-- `ρ_S(d) ≤ |S|`. -/
theorem rho422_le_card {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (d : ZMod N) :
    rho422 S d ≤ S.card := by
  classical
  unfold rho422
  apply Finset.card_le_card_of_injOn (fun p => p.2)
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  · intro p hp q hq hpq
    have hp0 : p.1 - p.2 = d := (Finset.mem_filter.mp hp).2
    have hq0 : q.1 - q.2 = d := (Finset.mem_filter.mp hq).2
    have e1 : p.1 = d + p.2 := by
      rw [← hp0]
      exact (sub_add_cancel p.1 p.2).symm
    have e2 : q.1 = d + q.2 := by
      rw [← hq0]
      exact (sub_add_cancel q.1 q.2).symm
    have hpq2 : p.2 = q.2 := hpq
    exact Prod.ext (by rw [e1, e2, hpq2]) hpq

/-- `∑_d ρ_S(d) = |S|²`. -/
theorem sum_rho422 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (∑ d : ZMod N, (((rho422 S d : ℕ)) : ℝ)) = (S.card : ℝ) ^ 2 := by
  classical
  have hnat : (∑ d ∈ Finset.univ, rho422 S d) = S.card * S.card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := S ×ˢ S) (t := Finset.univ)
      (f := fun p : ZMod N × ZMod N => p.1 - p.2)
      (by
        intro p _
        exact Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.card_product] at h
    simpa [rho422] using h.symm
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast at hcast
  rw [pow_two]
  exact hcast

/-- **Counting audit**: `ρ_S(d)=|S|` for all `d` forces `N=|S|`;
the assignment's "`|S|` times per `d`" is false for proper `S`. -/
theorem rho422_not_all_eq_card {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hSpos : 0 < S.card) (hSN : (S.card : ℝ) < (N : ℝ)) :
    ¬ ∀ d : ZMod N, rho422 S d = S.card := by
  classical
  intro hall
  have hsum := sum_rho422 S
  have hconst : (∑ d : ZMod N, (((rho422 S d : ℕ)) : ℝ))
      = (N : ℝ) * (S.card : ℝ) := by
    have hterm : ∀ d : ZMod N, (((rho422 S d : ℕ)) : ℝ) = ((S.card : ℕ) : ℝ) := by
      intro d
      rw [hall d]
    rw [Finset.sum_congr rfl (fun d _ => hterm d), Finset.sum_const,
      Finset.card_univ, ZMod.card N, nsmul_eq_mul]
  rw [hconst, pow_two] at hsum
  have hsne : ((S.card : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((S.card : ℕ) : ℝ) := by exact_mod_cast hSpos
    exact this.ne'
  have hNeq : (N : ℝ) = ((S.card : ℕ) : ℝ) := mul_right_cancel₀ hsne hsum
  linarith [hSN, hNeq]

/-- **Grouping identity**: `∑_{s,s'}ψ(2s−2s')R_S(2s−2s') =
∑_d ψ(2d)R_S(2d)ρ_S(d)` (with `ρ(d)` weights, not `|S|`). -/
theorem R422_group422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    (∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s'))
        * (((R422 S ((s + s) - (s' + s')) : ℕ)) : ℂ))
      = ∑ d : ZMod N, ψ (d + d) * (((R422 S (d + d) : ℕ)) : ℂ)
          * (((rho422 S d : ℕ)) : ℂ) := by
  classical
  have hterm : ∀ s s' : ZMod N, (s + s) - (s' + s') = (s - s') + (s - s') :=
    fun s s' => by abel
  calc (∑ s ∈ S, ∑ s' ∈ S, ψ ((s + s) - (s' + s'))
        * (((R422 S ((s + s) - (s' + s')) : ℕ)) : ℂ))
      = ∑ p ∈ S ×ˢ S, ψ ((p.1 - p.2) + (p.1 - p.2))
          * (((R422 S ((p.1 - p.2) + (p.1 - p.2)) : ℕ)) : ℂ) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun s _ =>
          Finset.sum_congr rfl (fun s' _ => ?_))
        rw [hterm s s']
    _ = ∑ d : ZMod N, ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 - p.2 = d),
          ψ (d + d) * (((R422 S (d + d) : ℕ)) : ℂ) := by
        have hfiber := Finset.sum_fiberwise_of_maps_to
          (s := S ×ˢ S) (t := Finset.univ)
          (g := fun p : ZMod N × ZMod N => p.1 - p.2)
          (fun p _ => Finset.mem_univ _)
          (fun p => ψ ((p.1 - p.2) + (p.1 - p.2))
            * (((R422 S ((p.1 - p.2) + (p.1 - p.2)) : ℕ)) : ℂ))
        rw [← hfiber]
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ d : ZMod N, ψ (d + d) * (((R422 S (d + d) : ℕ)) : ℂ)
          * (((rho422 S d : ℕ)) : ℂ) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_const, nsmul_eq_mul]
        unfold rho422
        ring

/-- **Exact factor audit**: `∑_d ψ(2d)R_S(2d) = (∑_{a∈S}ψ a)²`
(`Ŝ_un(ψ)²`, not `|Ŝ(2ψ)|²`). -/
theorem sum_R422_char422 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (ψ : AddChar (ZMod N) ℂ) :
    (∑ d : ZMod N, ψ (d + d) * (((R422 S (d + d) : ℕ)) : ℂ))
      = (∑ a ∈ S, ψ a) ^ 2 := by
  classical
  have hR : ∀ t : ZMod N, (((R422 S t : ℕ)) : ℂ)
      = ∑ z ∈ S, ind215 S (t - z) := by
    intro t
    unfold R422
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro z _
    simp [ind215_apply]
  have hbij : Function.Bijective (fun d : ZMod N => d + d) :=
    (injective_add_self_of_odd hNodd).bijective_of_finite
  calc (∑ d : ZMod N, ψ (d + d) * (((R422 S (d + d) : ℕ)) : ℂ))
      = ∑ t : ZMod N, ψ t * (((R422 S t : ℕ)) : ℂ) := by
        have hsum := Equiv.sum_comp
          (Equiv.ofBijective (fun d : ZMod N => d + d) hbij)
          (fun t => ψ t * (((R422 S t : ℕ)) : ℂ))
        exact hsum
    _ = ∑ t : ZMod N, ψ t * (∑ z ∈ S, ind215 S (t - z)) :=
        Finset.sum_congr rfl (fun t _ => by rw [hR t])
    _ = ∑ z ∈ S, ∑ t : ZMod N, ψ t * ind215 S (t - z) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ z ∈ S, ψ z * (∑ w ∈ S, ψ w) := by
        apply Finset.sum_congr rfl
        intro z _
        calc (∑ t : ZMod N, ψ t * ind215 S (t - z))
            = ∑ w : ZMod N, ψ (z + w) * ind215 S w := by
              refine (Fintype.sum_equiv (Equiv.addLeft z)
                (fun w => ψ (z + w) * ind215 S w)
                (fun t => ψ t * ind215 S (t - z)) ?_).symm
              intro w
              show ψ (z + w) * ind215 S w
                = ψ (z + w) * ind215 S (z + w - z)
              rw [add_sub_cancel_left]
          _ = ∑ w ∈ S, ψ (z + w) := by
              have hterm : ∀ w : ZMod N, ψ (z + w) * ind215 S w
                  = if w ∈ S then ψ (z + w) else 0 := by
                intro w
                by_cases hw : w ∈ S <;> simp [ind215_apply, hw]
              rw [Finset.sum_congr rfl (fun w _ => hterm w),
                Finset.sum_ite_mem, Finset.univ_inter]
          _ = ψ z * (∑ w ∈ S, ψ w) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro w _
              rw [AddChar.map_add_eq_mul]
    _ = (∑ a ∈ S, ψ a) ^ 2 := by
        rw [pow_two, Finset.sum_mul]

/-! ## §7. Level-1 `B_{1,ψ} ≤ B1sum/τ₁` and decay form -/

theorem extSet38_one_eq_fibre422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (y : Fin 1 → ZMod N) :
    Sub38ExtensionEnergy.extSet38 S 1 y = fibre1422 S (y 0) := by
  classical
  ext a
  rw [extSet38_one419, mem_fibre1422]

/-- `B_{1,ψ} ≤ B1sum422/τ₁` (weights `1/|E_y| ≤ 1/τ₁`, `good₁` injects via `y↦y 0`). -/
theorem specB215_one_le_B1sum422 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} (hτ₁ : 0 < τ₁) (ψ : AddChar (ZMod N) ℂ) :
    specB215 S τ₁ K 1 ψ ≤ B1sum422 S ψ / τ₁ := by
  classical
  unfold specB215 B1sum422
  rw [Finset.sum_div]
  apply Finset.sum_le_sum_of_injOn (fun y : Fin 1 → ZMod N => y 0)
  · intro y _ y' _ h
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi]
    exact h
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (mem_goodPrefixes_one419.mp hy).1
  · intro y hy
    have hτy : τ₁ ≤ (((fibre1422 S (y 0)).card : ℕ) : ℝ) := by
      rw [← extSet38_one_eq_fibre422]
      exact (mem_goodPrefixes_one419.mp hy).2
    rw [extSet38_one_eq_fibre422]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hτ₁ hτy
  · intro z _ _
    exact div_nonneg (sq_nonneg _) hτ₁.le

/-- **Level-1 decay form**: `B_{1,ψ} ≤ (|S|‖Ŝ(2ψ)‖² + |S|³/N²)/τ₁`
(vacuous by §4, but exact). -/
theorem specB215_one_le_decay422 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁ : 0 < τ₁) (_hK : 0 < K)
    (ψ : AddChar (ZMod N) ℂ) :
    specB215 S τ₁ K 1 ψ
      ≤ ((S.card : ℝ) * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2
          + (S.card : ℝ) ^ 3 / (N : ℝ) ^ 2) / τ₁ :=
  le_trans (specB215_one_le_B1sum422 hτ₁ ψ)
    ((div_le_div_iff_of_pos_right hτ₁).mpr (B1sum422_le_decay hNodd S ψ))

/-! ## §8. `Inside422`: split, outside-Spec bound, conditional close, failure -/

/-- Allowance at `r = 1` (verbatim `Inside419` RHS at `r=1`, with `τ(1)` kept). -/
noncomputable def allowance1422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) : ℝ :=
  (1 / 4) * (((S.card : ℕ) : ℝ) / (N : ℝ))
    * Sub44Propagation.tau44 τ₁ K 1
    * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℕ) : ℝ)

/-- Spectrum part of `M_D∖{0}`: `{ψ∈M_D∖{0} : η ≤ ‖μ̂(2ψ)‖}`. -/
noncomputable def specSet422 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (η : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Finset (AddChar (ZMod N) ℂ) :=
  ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)).filter
    (fun ψ => η ≤ ‖fourierCoeff (densityOfSubset S) (ψ + ψ)‖)

/-- Outside-spectrum part of `M_D∖{0}`: `{ψ : ‖μ̂(2ψ)‖ < η}`. -/
noncomputable def outSpecSet422 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (η : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Finset (AddChar (ZMod N) ℂ) :=
  ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)).filter
    (fun ψ => ¬ η ≤ ‖fourierCoeff (densityOfSubset S) (ψ + ψ)‖)

theorem mem_specSet422 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {η : ℝ}
    {D : Finset (AddChar (ZMod N) ℂ)} {ψ : AddChar (ZMod N) ℂ} :
    ψ ∈ specSet422 S η D
      ↔ ψ ∈ mainSet215 D ∧ ψ ≠ 0
        ∧ η ≤ ‖fourierCoeff (densityOfSubset S) (ψ + ψ)‖ := by
  simp only [specSet422, Finset.mem_filter, and_assoc]

theorem mem_outSpecSet422 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {η : ℝ}
    {D : Finset (AddChar (ZMod N) ℂ)} {ψ : AddChar (ZMod N) ℂ} :
    ψ ∈ outSpecSet422 S η D
      ↔ ψ ∈ mainSet215 D ∧ ψ ≠ 0
        ∧ ¬ η ≤ ‖fourierCoeff (densityOfSubset S) (ψ + ψ)‖ := by
  simp only [outSpecSet422, Finset.mem_filter, and_assoc]

/-- Outside-Spec bound expression from §3 decay + CS (see `outSpec422_le`). -/
noncomputable def outBound422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ : ℝ) : ℝ :=
  (S.card : ℝ) ^ 3 / (2 * τ₁)
    + (S.card : ℝ) ^ 3 * Real.sqrt ((S.card : ℕ) : ℝ) / τ₁

/-- **SpecPart422** (exact remaining hypothesis `Dev422`): the spectrum
part of `InsideAbs419` at `r=1` is `≤ allowance − outBound422`. -/
noncomputable def SpecPart422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  (N : ℝ) ^ 2 * (∑ ψ ∈ specSet422 S η D,
      ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K 1 ψ)
    ≤ allowance1422 S τ₁ K - outBound422 S τ₁

/-- Split `InsideAbs419` into spectrum + outside-spectrum parts (any `r`). -/
theorem insideAbs419_split422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) (η : ℝ) :
    InsideAbs419 S τ₁ K r D
      = (N : ℝ) ^ 2 * (∑ ψ ∈ specSet422 S η D,
            ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ)
        + (N : ℝ) ^ 2 * (∑ ψ ∈ outSpecSet422 S η D,
            ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ) := by
  classical
  unfold InsideAbs419 specSet422 outSpecSet422
  rw [← Finset.sum_filter_add_sum_filter_not
    ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))
    (fun ψ => η ≤ ‖fourierCoeff (densityOfSubset S) (ψ + ψ)‖)
    (fun ψ => ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ)]
  ring

/-- Outside Spec: `‖Ŝ(2ψ)‖ ≤ αη`. -/
theorem norm_Shat_le_of_outSpec422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)) (ψ : AddChar (ZMod N) ℂ)
    (hψ : ψ ∈ outSpecSet422 S η D) :
    ‖fourierCoeff (ind215 S) (ψ + ψ)‖
      ≤ (((S.card : ℕ) : ℝ) / (N : ℝ)) * η := by
  classical
  have hlt : ‖fourierCoeff (densityOfSubset S) (ψ + ψ)‖ ≤ η :=
    (not_le.mp (mem_outSpecSet422.mp hψ).2.2).le
  rw [norm_fourierCoeff_ind215_eq]
  exact mul_le_mul_of_nonneg_left hlt
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Doubling Parseval over the outside-Spec set: `∑‖Ŝ(2ψ)‖² ≤ α`. -/
theorem sum_norm_sq_outSpec422_le {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)) :
    (∑ ψ ∈ outSpecSet422 S η D,
        ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
      ≤ ((S.card : ℕ) : ℝ) / (N : ℝ) := by
  classical
  refine le_trans ?_ (sum_norm_sq_coeff_add_self_le hNodd S)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ψ hψ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ ψ, (mem_outSpecSet422.mp hψ).2.1⟩
  · intro ψ _ _
    exact sq_nonneg _

/-- Cauchy–Schwarz: `∑_{out}‖Ŝ(2ψ)‖ ≤ √|S|`. -/
theorem sum_norm_outSpec422_le {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)) :
    (∑ ψ ∈ outSpecSet422 S η D, ‖fourierCoeff (ind215 S) (ψ + ψ)‖)
      ≤ Real.sqrt (((S.card : ℕ)) : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hαnn : (0 : ℝ) ≤ ((S.card : ℕ) : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hcardle : (((outSpecSet422 S η D).card : ℕ) : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ (outSpecSet422 S η D)
    rw [AddChar.card_eq, ZMod.card N] at h
    exact_mod_cast h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (outSpecSet422 S η D)
    (fun ψ => ‖fourierCoeff (ind215 S) (ψ + ψ)‖) (fun _ => (1 : ℝ))
  have hsq : (∑ ψ ∈ outSpecSet422 S η D,
        ‖fourierCoeff (ind215 S) (ψ + ψ)‖) ^ 2
      ≤ ((S.card : ℕ) : ℝ) := by
    calc (∑ ψ ∈ outSpecSet422 S η D,
          ‖fourierCoeff (ind215 S) (ψ + ψ)‖) ^ 2
        ≤ (∑ ψ ∈ outSpecSet422 S η D,
            ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
          * (((outSpecSet422 S η D).card : ℕ) : ℝ) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using hcs
      _ ≤ (((S.card : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) :=
          mul_le_mul (sum_norm_sq_outSpec422_le hNodd S η D) hcardle
            (Nat.cast_nonneg _) hαnn
      _ = ((S.card : ℕ) : ℝ) := div_mul_cancel₀ _ hNne
  exact (Real.le_sqrt (Finset.sum_nonneg (fun ψ _ => norm_nonneg _))
    (Nat.cast_nonneg _)).mpr hsq

/-- **Outside-Spec bound (unconditional, at `r=1`)**:
`N²∑_{out}‖Ŝ(2ψ)‖B_{1,ψ} ≤ outBound422`, via §3 decay,
`∑‖Ŝ‖²≤α`, `∑‖Ŝ‖≤√|S|`, `η≤1/2`. -/
theorem outSpec422_le {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (D : Finset (AddChar (ZMod N) ℂ)) (η : ℝ)
    (hηnn : 0 ≤ η) (hηle : η ≤ 1 / 2) :
    (N : ℝ) ^ 2 * (∑ ψ ∈ outSpecSet422 S η D,
        ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K 1 ψ)
      ≤ outBound422 S τ₁ := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hτne : τ₁ ≠ 0 := hτ₁pos.ne'
  have hαnn : (0 : ℝ) ≤ ((S.card : ℕ) : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hterm : ∀ ψ ∈ outSpecSet422 S η D,
      ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K 1 ψ
        ≤ (((S.card : ℝ) * ((((S.card : ℕ) : ℝ) / (N : ℝ)) * η))
            * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2
          + (((S.card : ℝ) ^ 3 / (N : ℝ) ^ 2))
            * ‖fourierCoeff (ind215 S) (ψ + ψ)‖) / τ₁ := by
    intro ψ hψ
    have ha := norm_Shat_le_of_outSpec422 S η D ψ hψ
    have hann := norm_nonneg (fourierCoeff (ind215 S) (ψ + ψ))
    have hB := specB215_one_le_decay422 (S := S) hNodd hτ₁pos hKpos ψ
    calc ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K 1 ψ
        ≤ ‖fourierCoeff (ind215 S) (ψ + ψ)‖
            * (((S.card : ℝ) * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2
                + (S.card : ℝ) ^ 3 / (N : ℝ) ^ 2) / τ₁) :=
          mul_le_mul_of_nonneg_left hB hann
      _ = ((S.card : ℝ) * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 3
            + (((S.card : ℝ) ^ 3 / (N : ℝ) ^ 2))
              * ‖fourierCoeff (ind215 S) (ψ + ψ)‖) / τ₁ := by ring
      _ ≤ (((S.card : ℝ) * ((((S.card : ℕ) : ℝ) / (N : ℝ)) * η))
              * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2
            + (((S.card : ℝ) ^ 3 / (N : ℝ) ^ 2))
              * ‖fourierCoeff (ind215 S) (ψ + ψ)‖) / τ₁ := by
          apply (div_le_div_iff_of_pos_right hτ₁pos).mpr
          have hcube : ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 3
              ≤ ((((S.card : ℕ) : ℝ) / (N : ℝ)) * η)
                * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 := by
            have h1 : ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 3
                = ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2
                  * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ := by ring
            rw [h1]
            calc ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2
                  * ‖fourierCoeff (ind215 S) (ψ + ψ)‖
                ≤ ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2
                  * ((((S.card : ℕ) : ℝ) / (N : ℝ)) * η) :=
                  mul_le_mul_of_nonneg_left ha (sq_nonneg _)
              _ = ((((S.card : ℕ) : ℝ) / (N : ℝ)) * η)
                  * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 := by ring
          have hmul := mul_le_mul_of_nonneg_left hcube
            (Nat.cast_nonneg (S.card))
          linarith [hmul]
  have hsumle : (∑ ψ ∈ outSpecSet422 S η D,
        ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K 1 ψ)
      ≤ (((S.card : ℝ) * ((((S.card : ℕ) : ℝ) / (N : ℝ)) * η))
            * (∑ ψ ∈ outSpecSet422 S η D,
                ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
          + (((S.card : ℝ) ^ 3 / (N : ℝ) ^ 2))
            * (∑ ψ ∈ outSpecSet422 S η D,
                ‖fourierCoeff (ind215 S) (ψ + ψ)‖)) / τ₁ := by
    refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  calc (N : ℝ) ^ 2 * (∑ ψ ∈ outSpecSet422 S η D,
        ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K 1 ψ)
      ≤ (N : ℝ) ^ 2 * ((((S.card : ℝ) * ((((S.card : ℕ) : ℝ) / (N : ℝ)) * η))
              * (∑ ψ ∈ outSpecSet422 S η D,
                  ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
            + (((S.card : ℝ) ^ 3 / (N : ℝ) ^ 2))
              * (∑ ψ ∈ outSpecSet422 S η D,
                  ‖fourierCoeff (ind215 S) (ψ + ψ)‖)) / τ₁) :=
        mul_le_mul_of_nonneg_left hsumle (pow_nonneg (Nat.cast_nonneg _) 2)
    _ ≤ (N : ℝ) ^ 2 * ((((S.card : ℝ) * ((((S.card : ℕ) : ℝ) / (N : ℝ)) * η))
              * (((S.card : ℕ) : ℝ) / (N : ℝ))
            + (((S.card : ℝ) ^ 3 / (N : ℝ) ^ 2))
              * Real.sqrt (((S.card : ℕ)) : ℝ)) / τ₁) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) 2)
        apply (div_le_div_iff_of_pos_right hτ₁pos).mpr
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (sum_norm_sq_outSpec422_le hNodd S η D)
            (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg hαnn hηnn))
        · exact mul_le_mul_of_nonneg_left
            (sum_norm_outSpec422_le hNodd S η D)
            (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
              (pow_nonneg (Nat.cast_nonneg _) 2))
    _ ≤ (N : ℝ) ^ 2 * ((((S.card : ℝ)
              * ((((S.card : ℕ) : ℝ) / (N : ℝ)) * (1 / 2)))
              * (((S.card : ℕ) : ℝ) / (N : ℝ))
            + (((S.card : ℝ) ^ 3 / (N : ℝ) ^ 2))
              * Real.sqrt (((S.card : ℕ)) : ℝ)) / τ₁) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) 2)
        apply (div_le_div_iff_of_pos_right hτ₁pos).mpr
        gcongr
    _ = outBound422 S τ₁ := by
        unfold outBound422
        field_simp

/-- **`Inside422` modulo exactly `SpecPart422`** (at `r=1`):
outside-Spec unconditional (`outSpec422_le`), spectrum part is the
hypothesis. See `specPart422_impossible422`: the hypothesis is in
fact unsatisfiable — the route fails (audit). -/
theorem insideAbs419_one_le_allowance422_of_specPart422
    {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (D : Finset (AddChar (ZMod N) ℂ)) (η : ℝ)
    (hηnn : 0 ≤ η) (hηle : η ≤ 1 / 2)
    (hSpec : SpecPart422 S τ₁ K η D) :
    InsideAbs419 S τ₁ K 1 D ≤ allowance1422 S τ₁ K := by
  rw [insideAbs419_split422 S τ₁ K 1 D η]
  have hout := outSpec422_le hNodd S hτ₁pos hKpos D η hηnn hηle
  unfold SpecPart422 at hSpec
  linarith [hSpec, hout]

/-! ## §9. Audits: `outBound422 > allowance`; `SpecPart422` impossible;
`η`-route countermodel; `term219` at `r=1` -/

/-- **Audit**: `allowance1422 < outBound422` whenever `τ₁ ≤ |S|`
(and `0<|S|`, i.e. given `τ₁>0`). The CS-deviation bound therefore
always exceeds the allowance: the decay route cannot close. -/
theorem allowance1422_lt_outBound422 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁)
    (hτleS : τ₁ ≤ (S.card : ℝ)) :
    allowance1422 S τ₁ K < outBound422 S τ₁ := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hsR : (0 : ℝ) < ((S.card : ℕ) : ℝ) := by exact_mod_cast hSpos
  have hsne : ((S.card : ℕ) : ℝ) ≠ 0 := hsR.ne'
  have hαle1 : (((S.card : ℕ) : ℝ) / (N : ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hg1 : (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℕ) : ℝ)
      ≤ ((S.card : ℕ) : ℝ) := card_goodPrefixes_one_le419
  have step1 : (1 / 4) * ((((S.card : ℕ) : ℝ) / (N : ℝ))) * τ₁
        * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℕ) : ℝ)
      ≤ (1 / 4) * 1 * ((S.card : ℕ) : ℝ)
        * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hαle1 (by norm_num))
        hτleS hτ₁pos.le (by norm_num)) (Nat.cast_nonneg _)
  have step2 : (1 / 4) * 1 * ((S.card : ℕ) : ℝ)
        * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℕ) : ℝ)
      ≤ (1 / 4) * 1 * ((S.card : ℕ) : ℝ) * ((S.card : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hg1 (by positivity)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (((S.card : ℕ)) : ℝ) :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
      (by simp only [one_pow]; exact_mod_cast hSpos)
  have hσ : ((S.card : ℝ)) ^ 2 ≤ outBound422 S τ₁ := by
    unfold outBound422
    have hterm1nn : (0 : ℝ)
        ≤ ((S.card : ℝ)) ^ 3 / (2 * τ₁) :=
      div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
        (mul_nonneg (by norm_num) hτ₁pos.le)
    have hterm2ge : ((S.card : ℝ)) ^ 2
        ≤ ((S.card : ℝ)) ^ 3 * Real.sqrt (((S.card : ℕ)) : ℝ) / τ₁ := by
      calc ((S.card : ℝ)) ^ 2
          = ((S.card : ℝ)) ^ 3 / ((S.card : ℕ) : ℝ) := by
            field_simp
        _ ≤ ((S.card : ℝ)) ^ 3 / τ₁ :=
            div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) 3)
              hτ₁pos hτleS
        _ ≤ ((S.card : ℝ)) ^ 3
              * Real.sqrt (((S.card : ℕ)) : ℝ) / τ₁ := by
            rw [div_le_div_iff_of_pos_right hτ₁pos]
            have hprod := mul_nonneg (pow_nonneg (Nat.cast_nonneg (S.card)) 3)
              (sub_nonneg.mpr hsqrt1)
            nlinarith [hprod]
    linarith [hterm1nn, hterm2ge]
  calc allowance1422 S τ₁ K
      = (1 / 4) * ((((S.card : ℕ) : ℝ) / (N : ℝ))) * τ₁
          * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℕ) : ℝ) := by
        unfold allowance1422
        rw [Sub44Propagation.tau44_one]
    _ ≤ ((S.card : ℝ)) ^ 2 / 4 := by
        have heq : (1 / 4) * 1 * ((S.card : ℕ) : ℝ) * ((S.card : ℕ) : ℝ)
            = ((S.card : ℝ)) ^ 2 / 4 := by ring
        linarith [step1, step2, heq.le]
    _ < ((S.card : ℝ)) ^ 2 := by
        have hpos2 : (0 : ℝ) < ((S.card : ℝ)) ^ 2 := pow_pos hsR 2
        linarith [hpos2]
    _ ≤ outBound422 S τ₁ := hσ

/-- **Failure formalized**: `SpecPart422` is impossible (its RHS
`allowance − outBound422 < 0 ≤` spectrum sum), so
`insideAbs419_one_le_allowance422_of_specPart422` is vacuous and the
`B1`-decay route at deviation scale `|S|³` cannot prove `Inside419`. -/
theorem specPart422_impossible422 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁)
    (hτleS : τ₁ ≤ (S.card : ℝ)) (η : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    ¬ SpecPart422 S τ₁ K η D := by
  classical
  intro hSpec
  have hnn : (0 : ℝ) ≤ (N : ℝ) ^ 2 * (∑ ψ ∈ specSet422 S η D,
        ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K 1 ψ) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2)
      (Finset.sum_nonneg (fun ψ _ =>
        mul_nonneg (norm_nonneg _) (specB215_nonneg S τ₁ K 1 ψ)))
  have hlt : allowance1422 S τ₁ K < outBound422 S τ₁ :=
    allowance1422_lt_outBound422 hSpos hτ₁pos hτleS
  unfold SpecPart422 at hSpec
  linarith [hSpec, hnn, hlt]

/-- **η-route countermodel**: even with `‖Ŝ‖≤αη` on the outside part
and `η² ≤ term219(1) = τ³g/(32N²s²)`, the resulting bound
`(s³η+s⁴η)/τ` does not imply `≤ allowance` in general. -/
theorem eta_route_bound_not_le_allowance422 :
    ∃ s N τ g η : ℝ, 0 < s ∧ s ≤ N ∧ 0 < τ ∧ τ ≤ s ∧ 0 < g ∧ g ≤ s
      ∧ 0 < η ∧ η ≤ 1 / 2 ∧ η ^ 2 ≤ τ ^ 3 * g / (32 * N ^ 2 * s ^ 2)
      ∧ ¬ ((s ^ 3 * η + s ^ 4 * η) / τ ≤ (1 / 4) * (s / N) * τ * g) := by
  refine ⟨100, 10000, 1, 100, 1 / 600000, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- `term219` at `r=1` (verbatim Sub219 def, `τ(1)=τ₁`). -/
theorem term219_one422 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) :
    term219 S τ₁ K 1
      = τ₁ ^ 3 * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℕ) : ℝ)
        / (32 * (N : ℝ) ^ 2 * ((S.card : ℕ) : ℝ) ^ 2) := by
  unfold term219
  rw [Sub44Propagation.tau44_one]
  push_cast
  rw [show ((1 : ℝ) + 1) = 2 by norm_num]
  have hd : (16 : ℝ) * 2 * (N : ℝ) ^ 2 * (((S.card : ℕ) : ℝ)) ^ 2
      = 32 * (N : ℝ) ^ 2 * (((S.card : ℕ) : ℝ)) ^ 2 := by ring
  rw [hd]

end Erdos787Analytic.Sub423Decay

#print axioms Erdos787Analytic.Sub423Decay.B1sum422_mul_eq
#print axioms Erdos787Analytic.Sub423Decay.mainTerm422_eq
#print axioms Erdos787Analytic.Sub423Decay.B1sum422_eq_main_add_dev
#print axioms Erdos787Analytic.Sub423Decay.dev422_norm_le
#print axioms Erdos787Analytic.Sub423Decay.B1sum422_le_decay
#print axioms Erdos787Analytic.Sub423Decay.B1sum422_le_trivial
#print axioms Erdos787Analytic.Sub423Decay.decay422_vacuous
#print axioms Erdos787Analytic.Sub423Decay.devSum422_eq
#print axioms Erdos787Analytic.Sub423Decay.rho422_not_all_eq_card
#print axioms Erdos787Analytic.Sub423Decay.R422_group422
#print axioms Erdos787Analytic.Sub423Decay.sum_R422_char422
#print axioms Erdos787Analytic.Sub423Decay.specB215_one_le_decay422
#print axioms Erdos787Analytic.Sub423Decay.insideAbs419_split422
#print axioms Erdos787Analytic.Sub423Decay.outSpec422_le
#print axioms Erdos787Analytic.Sub423Decay.insideAbs419_one_le_allowance422_of_specPart422
#print axioms Erdos787Analytic.Sub423Decay.allowance1422_lt_outBound422
#print axioms Erdos787Analytic.Sub423Decay.specPart422_impossible422
#print axioms Erdos787Analytic.Sub423Decay.eta_route_bound_not_le_allowance422
#print axioms Erdos787Analytic.Sub423Decay.term219_one422
