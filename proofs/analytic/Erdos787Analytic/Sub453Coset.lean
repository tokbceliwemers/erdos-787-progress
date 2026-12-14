import Erdos787Analytic.Sub449OutSpan
import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.Sub438Trim
import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.BohrSets

/-!
# Sub452 — transversal smoothing vs coset equidistribution

Scratch only: `C:\Temp\opencode\sub452_coset.lean`.
Namespace `Erdos787Analytic.Sub453Coset`.
Verify: `lake env lean C:\Temp\opencode\sub452_coset.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verbatim inputs (read in tree)

* Sub449 `inSum_norm_le448` (`Sub449OutSpan.lean:237-278`):
  `‖relCoeff264 W χ‖ ≤ η` on `spanChars268 γ ∖ {0}` implies
  `‖inSum448 γ W X' T‖ ≤ η·(card G/√(|T||X'|))`;
  `outspan448_core` (`:285-322`): deviation
  `ε ≤ |discNorm442 (bohrSet Γ ρ) W X' T − |B|/card G|` plus
  `‖inSum448‖ ≤ (card G/|B|)(ε/2)` imply Sub446 `hOut` at `ε/2`;
  `SamplerDefect448` (`:166-175`), whose Fourier conjunct
  `‖relCoeff264 W χ‖ ≤ 2^{-s}` on `spanΓ∖{0}` Sub449 §4 (gap 3)
  already flags as **false for `χ = γ_i`** via
  `BohrSets.norm_avg_char_sub_one_le` when `W ⊆ Bohr(Γ,ρ)`.
  Proved again below as `not_pointwise_fourier452` (§3).
* Sub446 `discNorm442_eq442` (`Sub446Cor.lean:397-404`):
  `((discNorm442 B W X' T:ℝ):ℂ) = ((B.card:ℂ)/(card G:ℂ))·
   ∑χ, rel_W χ·conj(rel_T χ)·conj(rel_{X'} χ)`, `χ=0` term `=|B|/card G`;
  `cor442_proved` hypothesis `hOut` (`:609-614`):
  `((card G)/|B|)·ε ≤ ‖∑_{χ∉spanΓ} conj(rel_Tχ·rel_{X'}χ)·rel_Wχ‖`.
* Sub438 `trim438_spec438` (`Sub438Trim.lean:320-331`): bad carrier
  `T i` of relative size `≥1/(10000·d·k)`, double average `≤1−1/d`,
  i.e. `discNorm442 B W X' T ≤ 1−ε` at `ε=1/d` in carrier scaling
  (trivial term `|B|/card G`, **not** `1`; deviation `hDev` is extra).
* Sub317 `lpSampling267_proved268` (`Sub317Sampling.lean:1905-1907`)
  proves `LpSampling267` (`Sub311SsP.lean:375-388`) at
  `C0 = C0268 = 4096001`: budget
  `C0·p·kk²·log(2K)/epsp²+1 ≤ Dexp`, sample `T ⊆ Bohr(Γ₀,ρ)`,
  `exp(−Dexp)|Bohr| ≤ |T|`, and for tuples `a b : Fin kk → G` in `T`,
  `lpAvgPow267 (τ_{∑(b−a)}(1_A*1_L) − 1_A*1_L) p
   ≤ epsp^p·(|A|/|G|)^p·(|L|/|G|)`: free-`ε` defect for **tuple**
  translates from the sample, in particular only for shifts from
  `T−T⊆Bohr−Bohr`, at density `exp(−Dexp)`.  It does **not** give a
  defect for arbitrary translates, nor for coset representatives.
* BohrSets: `bohrSet Γ ρ = {x | ∀γ∈Γ, ‖γ x−1‖≤ρ}` (`BohrSets.lean:27`),
  `norm_avg_char_sub_one_le` (`:385-388`).
* Annihilator form: `annihilator216 D := univ.filter (fun x => ∀ψ ∈
  mainSet215 D, ψ x = 1)` (`Sub216L2Pair.lean:840-842`); here
  `annSpan452 γ` is the same form over `spanChars268 γ`, and
  `annSpan452 γ = coordKer γ = coordKerSubgroup γ` is proved (§1):
  `H := ann(spanΓ) = ker Φ_γ`, `H ⊆ Bohr(Γ,ρ)` for every `ρ ≥ 0`,
  and `Bohr(Γ,ρ)` is `H`-periodic.
* Character vanishing on a finite group: Mathlib
  `AddChar.sum_eq_zero_iff_ne_zero` (`∑x, ψ x = 0 ↔ ψ ≠ 0`), the same
  lemma used in-tree e.g. `MidpointCount.lean:16045`,
  `Sub355DblEta2.lean:102` (Sub215FourierPair uses
  `AddChar.sum_apply_eq_ite`/`sum_char_mul_conj` for the dual sum).

## What is proved here

1. **Transversal smoothing (exact, §2).**  `trans452 γ` = image of
   `Quotient.out` over `G ⧸ coordKerSubgroup γ` (one rep per
   `H`-coset), `|trans452 γ| = |G ⧸ H|`, `|trans|·|H| = |G|`
   (`card_trans_mul_card452`; `ZMod N` form `trans452_card_zmod452`).
   For `ν = uniform(trans452 γ)`,
   `ν̂(χ) := |R|⁻¹∑_{r∈R} χ(r)` satisfies `ν̂(0)=1`,
   `‖ν̂(χ)‖≤1`, and `ν̂(χ)=0` for every `χ∈spanΓ∖{0}`: `χ` descends
   via `charQuotLift` to a nontrivial quotient character, whose sum
   over the quotient is `0` (`AddChar.sum_eq_zero_iff_ne_zero`).
   This kills in-span terms **exactly**, with no smallness claim.
2. **Smoothed discrepancy (§4).**  `discSmooth452 B W X' T R` is the
   `T×X'×R` average of `1_W(x+y+h)/γ_W`; proved
   `discSmooth452_eq452` (adaptation of `discNorm442_eq442` via
   `h`-translates of `T` and `relCoeff_image_add452`):
   `D_ν = (|B|/|G|)·∑χ ν̂(χ)·rel_Wχ·conj(rel_Tχ)·conj(rel_{X'}χ)`.
   For `R=trans452 γ`, `D_ν = (|B|/|G|)(1+outSumSmooth452)` with
   `outSumSmooth452 = ∑_{χ∉spanΓ} ν̂(χ)·term448 χ` (in-span killed).
3. **Deviation (§5–§7).**  `|D_ν−|B|/|G|| ≥ ε−Δ` from original
   deviation `ε` and defect `|D_ν−D|≤Δ` (triangle), hence
   `(|G|/|B|)(ε−Δ) ≤ ‖outSumSmooth452‖`; weighted extraction
   `cor452_of_smoothDev452` then gives an active `χ∉spanΓ` with
   `min((ε−Δ)²αδB,1/16) ≤ τE²` (Sub446 `cor442_proved` shape,
   via `scalar_exists_of_mass442` with `aχ = ν̂(χ)·rel_W χ` and
   `‖ν̂‖≤1`).  The defect hypothesis `|D_ν−D|≤Δ` with `Δ<ε` is
   **isolated, not proved**: §4b proves no transversal lies in
   `Bohr(Γ,ρ)` unless `Bohr(Γ,ρ)=G` (Bohr is `H`-periodic, a
   transversal meets every coset), so sampling defect on a Bohr
   sample (`Sub317`, density `exp(−Dexp)≪1`) cannot control
   arbitrary transversal reps.  This is the obstruction.
4. **Coset route (§6).**  `inSum_gen452` (Sub449 proof generalised
   to any coefficient `aχ`): pointwise `‖aχ‖≤η` on `spanΓ∖{0}`
   gives `‖∑_{span∖0} conj(rel_T·rel_{X'})·a‖ ≤ η|G|/√(|T||X'|)`.
   Decomposition `inSum_decomp452`:
   `rel_W = (rel_W−rel_B) + rel_B` on span; coset equidistribution
   of `W` relative to `B=Bohr(Γ,ρ)` controls only the deviation
   part `rel_W−rel_B` (at `χ=γ_i` both terms are `≈1`, difference
   `≤2ρ`; the pointwise bound `‖rel_W‖≤η` with `η<1−ρ` is false,
   §3).  The `rel_B` part is **not** small from equidistribution
   alone, so `inSum_coset452` (which assumes the pointwise bound)
   is recorded as a conditional skeleton matching Sub449
   `outspan448_core`, with its hypothesis flagged false in the
   Bohr regime.  Level choice `exists_level452`:
   `C_γ·2^{−s} ≤ (ε/2)√(α·δB)` for some `s` (Archimedean), and
   `√(|T||X'|)/|B| ≥ √(α·δB)` (`sqrt_card_div452_ge`), so
   `η= C_γ·2^{−s}` with `2^{−s} ≤ (ε/2)√(αδB)/C_γ` is the
   `s`-choice the conditional route would need.
5. **Rank arithmetic (§8).**  `Dexp452` is the Sub317 budget
   `C0268·p·kk²·log(2K)/epsp²+1`; `Dexp452_le452` bounds it by
   `C0268·P·KK²·L·exp(2E)+1` under `p≤P`, `kk≤KK`, `log(2K)≤L`,
   `epsp ≥ exp(−E)`; `log_rank452_le452` gives
   `log(steps·Dexp) ≤ log steps + log(C0268·P·KK²·L+1) + 2E`.
   With `E = O(H²)` (from `s=O(H)`, `γ ≥ exp(−5000H)`-type lower
   bounds on `epsp` as parameter hypotheses, not proved here),
   log-volume is `O(H²)+log poly ≪ k¹³H⁹` since
   `H² ≤ k¹³H⁹` (`H_sq_le452`).  Rank itself `exp(O(H²))·poly`
   is fine; only its logarithm enters volume.

## Gaps (isolated hypotheses, not proved)

* `hDev` (deviation from `|B|/|G|`) does not follow from trim
  `discNorm442 ≤ 1−ε` (Sub449 gap 1).
* Smoothing defect `|D_ν−D|≤Δ<ε` for transversal `ν`: uncontrolled,
  transversal reps need not lie in the Sub317 sample `T⊆Bohr`
  (density `exp(−Dexp)`), and `trans452 γ ⊆ Bohr(Γ,ρ)` forces
  `Bohr=G` (§4b).  Weighted transversal / `R∩B'` variants lose
  `ν̂=0` on span (character sum over a proper subset of cosets).
* Pointwise Fourier bound on `spanΓ∖{0}`: false for `γ_i` (§3).
  The `rel_B` summand in `inSum_decomp452` is not bounded by
  coset equidistribution alone; a small in-span **sum** bound
  would need extra input beyond `W`-equidistribution over
  `H`-cosets in `B`.
* `LpSampling267` gives tuple translates `∑(b−a)`, `b,a∈T`, for
  `convExp (indFun263 A)(indFun263 L)`; specializing to
  `ind442 W` translates by all of `H`/`B'` is not in tree
  (Sub449 gap 2, same here).
* Rank instantiation (`p,kk,K,epsp,s` numeric bounds in terms of
  `k,H,α,δB,ε`) is parameter bookkeeping (§8 hypotheses), not a
  derivation from the `SamplerAssembly` ledger.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub311SsP
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub449OutSpan

namespace Erdos787Analytic.Sub453Coset

set_option maxHeartbeats 800000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. `H := ann(spanΓ) = coordKerSubgroup γ` -/

/-- Annihilator of `spanChars268 γ`, in the `annihilator216` form:
`{x | ∀ψ ∈ spanΓ, ψ x = 1}`. -/
noncomputable def annSpan452 {r : ℕ} (γ : Fin r → AddChar G ℂ) : Finset G :=
  Finset.univ.filter (fun x => ∀ ψ ∈ spanChars268 γ, ψ x = 1)

theorem mem_annSpan452 {r : ℕ} {γ : Fin r → AddChar G ℂ} {x : G} :
    x ∈ annSpan452 γ ↔ ∀ ψ ∈ spanChars268 γ, ψ x = 1 := by
  simp [annSpan452]

/-- Each generator lies in the span: `γ i` is trivial on `coordKer γ`. -/
theorem gamma_mem_spanChars452 {r : ℕ} (γ : Fin r → AddChar G ℂ) (i : Fin r) :
    γ i ∈ spanChars268 γ :=
  mem_spanChars268.mpr fun y hy => mem_coordKer.mp hy i

/-- **`ann(spanΓ) = coordKer γ` (as finsets).** -/
theorem annSpan452_eq_coordKer452 {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    annSpan452 γ = coordKer γ := by
  ext x
  simp only [mem_annSpan452]
  constructor
  · intro hx
    rw [mem_coordKer]
    intro i
    exact hx (γ i) (gamma_mem_spanChars452 γ i)
  · intro hx ψ hψ
    exact (mem_spanChars268.mp hψ) x hx

/-- **`H := coordKerSubgroup γ` is the annihilator subgroup of spanΓ.** -/
theorem mem_annSpan_iff_mem452 {r : ℕ} {γ : Fin r → AddChar G ℂ} {x : G} :
    x ∈ annSpan452 γ ↔ x ∈ coordKerSubgroup γ := by
  rw [annSpan452_eq_coordKer452]
  exact mem_coordKer.trans mem_coordKerSubgroup.symm

/-- `H ⊆ Bohr(Γ,ρ)` for every `ρ ≥ 0`: `γ_i(h)=1` on `H`. -/
theorem coordKerSubgroup_subset_bohrSet452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ x ∈ coordKerSubgroup γ, x ∈ bohrSet (Finset.univ.image γ) ρ := by
  intro x hx
  rw [mem_bohrSet]
  intro ψ hψ
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hψ
  have h1 : γ i x = 1 := mem_coordKerSubgroup.mp hx i
  simp [h1, hρ]

/-- `Bohr(Γ,ρ)` is `H`-periodic: `x+h ∈ Bohr ↔ x ∈ Bohr` for `h ∈ H`. -/
theorem bohrSet_add_mem_iff452 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {x h : G} (hh : h ∈ coordKerSubgroup γ) :
    x + h ∈ bohrSet (Finset.univ.image γ) ρ ↔
      x ∈ bohrSet (Finset.univ.image γ) ρ := by
  have heq : ∀ ψ ∈ Finset.univ.image γ, ψ (x + h) = ψ x := by
    intro ψ hψ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hψ
    rw [AddChar.map_add_eq_mul, mem_coordKerSubgroup.mp hh i, mul_one]
  constructor <;> intro hx
  · rw [mem_bohrSet] at hx ⊢
    intro ψ hψ
    rw [← heq ψ hψ]
    exact hx ψ hψ
  · rw [mem_bohrSet] at hx ⊢
    intro ψ hψ
    rw [heq ψ hψ]
    exact hx ψ hψ

/-! ## §2. Transversal and its Fourier transform `ν̂` -/

/-- Transversal of `H`-cosets: one `Quotient.out` representative per
class in `G ⧸ coordKerSubgroup γ`. -/
noncomputable def trans452 {r : ℕ} (γ : Fin r → AddChar G ℂ) : Finset G :=
  Finset.univ.image (fun q : G ⧸ coordKerSubgroup γ => Quotient.out q)

theorem out452_injective {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    Function.Injective (fun q : G ⧸ coordKerSubgroup γ => Quotient.out q) := by
  intro a b hab
  have hab' : Quotient.out a = Quotient.out b := hab
  have ha := Quotient.out_eq a
  have hb := Quotient.out_eq b
  rw [hab'] at ha
  rw [← ha, hb]

theorem trans452_card452 {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    (trans452 γ).card = Fintype.card (G ⧸ coordKerSubgroup γ) := by
  unfold trans452
  rw [Finset.card_image_of_injective _ (out452_injective γ), Finset.card_univ]

theorem trans452_nonempty452 {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    (trans452 γ).Nonempty := by
  refine ⟨Quotient.out (0 : G ⧸ coordKerSubgroup γ), ?_⟩
  unfold trans452
  exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩

/-- `Nat.card ↥H = |coordKer γ|` (the finset `coordKer γ`). -/
theorem card_coordKerSubgroup452 {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    Nat.card (coordKerSubgroup γ) = (coordKer γ).card := by
  have hfun : (fun x : G => x ∈ coordKerSubgroup γ) =
      (fun x : G => x ∈ coordKer γ) := by
    funext x
    exact propext (mem_coordKerSubgroup.trans mem_coordKer.symm)
  have e : (coordKerSubgroup γ) ≃ (coordKer γ) :=
    Equiv.subtypeEquivProp hfun
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **`|R|·|H| = |G|` for the transversal `R`.** -/
theorem card_trans_mul_card452 {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    (trans452 γ).card * (coordKer γ).card = Fintype.card G := by
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (coordKerSubgroup γ)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_coordKerSubgroup452, ← trans452_card452] at h
  exact h.symm

/-- `ZMod N` form: `|R|·|H| = N`, i.e. `|R| = N/|H|`. -/
theorem trans452_card_zmod452 {r : ℕ} {N : ℕ} [NeZero N]
    (γ : Fin r → AddChar (ZMod N) ℂ) :
    (trans452 γ).card * (coordKer γ).card = N := by
  have h := card_trans_mul_card452 γ
  rwa [ZMod.card N] at h

/-- Fourier transform of the uniform measure on a finset `R`:
`ν̂(χ) = (1/|R|)∑_{r∈R} χ(r)` (no conjugate, as assigned). -/
noncomputable def nuHat452 (R : Finset G) (χ : AddChar G ℂ) : ℂ :=
  ((R.card : ℂ))⁻¹ * ∑ r ∈ R, χ r

theorem nuHat452_zero452 {R : Finset G} (hR : R.Nonempty) :
    nuHat452 R 0 = 1 := by
  have hc : ((R.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hR).ne'
  unfold nuHat452
  simp [hc]

theorem nuHat452_norm_le_one452 {R : Finset G} (hR : R.Nonempty)
    (χ : AddChar G ℂ) : ‖nuHat452 R χ‖ ≤ 1 := by
  have hpos : (0 : ℝ) < (R.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hR
  unfold nuHat452
  rw [norm_mul]
  have h1 : ‖((R.card : ℂ))⁻¹‖ = ((R.card : ℝ))⁻¹ := by simp
  rw [h1]
  have hsum : ‖∑ r ∈ R, χ r‖ ≤ (R.card : ℝ) := by
    calc ‖∑ r ∈ R, χ r‖ ≤ ∑ r ∈ R, ‖χ r‖ := norm_sum_le _ _
      _ = (R.card : ℝ) := by simp [AddChar.norm_apply]
  calc ((R.card : ℝ))⁻¹ * ‖∑ r ∈ R, χ r‖
      ≤ ((R.card : ℝ))⁻¹ * (R.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- **Character sum over a transversal vanishes on span∖{0}:**
`∑_{r∈R} χ(r) = ∑_{q∈G⧸H} χ̄(q) = 0`, since `χ∈spanΓ` is trivial
on `H`, descends via `charQuotLift`, and `χ̄≠0`. -/
theorem sum_trans452_eq_zero452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {χ : AddChar G ℂ} (hχ : χ ∈ spanChars268 γ) (hχ0 : χ ≠ 0) :
    (∑ r ∈ trans452 γ, χ r) = 0 := by
  classical
  have htriv : ∀ y ∈ coordKerSubgroup γ, χ y = 1 := by
    intro y hy
    exact (mem_spanChars268.mp hχ) y
      (mem_coordKer.mpr (mem_coordKerSubgroup.mp hy))
  set χQ := charQuotLift χ htriv with hχQdef
  have hsum : (∑ r ∈ trans452 γ, χ r) =
      ∑ q : G ⧸ coordKerSubgroup γ, χQ q := by
    unfold trans452
    rw [Finset.sum_image (fun a _ b _ hab => (out452_injective γ) hab)]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hmk : QuotientAddGroup.mk' (coordKerSubgroup γ)
        (Quotient.out q) = q := Quotient.out_eq q
    have h := charQuotLift_comp_mk χ htriv (Quotient.out q)
    rw [hmk] at h
    exact h.symm
  rw [hsum, AddChar.sum_eq_zero_iff_ne_zero]
  intro hzero
  apply hχ0
  ext x
  have hx : χQ (QuotientAddGroup.mk' (coordKerSubgroup γ) x) = χ x :=
    charQuotLift_comp_mk χ htriv x
  rw [hzero] at hx
  simpa using hx.symm

/-- **`ν̂(χ)=0` for `χ ∈ spanΓ∖{0}`, `ν = uniform(transversal)`.** -/
theorem nuHat_trans452_eq_zero452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {χ : AddChar G ℂ} (hχ : χ ∈ spanChars268 γ) (hχ0 : χ ≠ 0) :
    nuHat452 (trans452 γ) χ = 0 := by
  unfold nuHat452
  rw [sum_trans452_eq_zero452 hχ hχ0, mul_zero]

theorem nuHat_trans452_zero452 {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    nuHat452 (trans452 γ) 0 = 1 :=
  nuHat452_zero452 (trans452_nonempty452 γ)

/-! ## §3. The pointwise Fourier conjunct is false for `χ = γ_i` -/

/-- `‖relCoeff264 W (γ_i) − 1‖ ≤ ρ` for `W ⊆ Bohr(Γ,ρ)`
(`BohrSets.norm_avg_char_sub_one_le` in `relCoeff264` form). -/
theorem relCoeff_gamma_sub_one_le452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} {W : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ) (i : Fin r) :
    ‖relCoeff264 W (γ i) - 1‖ ≤ ρ := by
  have h := norm_avg_char_sub_one_le hW hWsub (γ := γ i)
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  rwa [relCoeff264_apply442 hW]

/-- Hence `‖relCoeff264 W (γ_i)‖ ≥ 1−ρ`: not small. -/
theorem one_sub_le_norm_relCoeff_gamma452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} {W : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ) (i : Fin r) :
    1 - ρ ≤ ‖relCoeff264 W (γ i)‖ := by
  have hle := relCoeff_gamma_sub_one_le452 hW hWsub i
  have htri := norm_sub_norm_le (1 : ℂ) (relCoeff264 W (γ i))
  rw [norm_one, norm_sub_rev (1 : ℂ) (relCoeff264 W (γ i))] at htri
  linarith

/-- **Sub449 gap 3, formalised:** no bound `‖rel_W χ‖ ≤ η` on all of
`spanΓ∖{0}` with `η < 1−ρ` can hold when `W ⊆ Bohr(Γ,ρ)`, `γ_i≠0`. -/
theorem not_pointwise_fourier452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ η : ℝ} {W : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ) (i : Fin r)
    (hγi : γ i ≠ 0) (hη : η < 1 - ρ) :
    ¬ ∀ χ ∈ spanChars268 γ, χ ≠ 0 → ‖relCoeff264 W χ‖ ≤ η := by
  intro hall
  have h1 := hall (γ i) (gamma_mem_spanChars452 γ i) hγi
  have h2 := one_sub_le_norm_relCoeff_gamma452 hW hWsub i
  linarith

/-! ## §4. Smoothed discrepancy and the transversal obstruction -/

/-- Smoothed discrepancy: `T×X'×R` average of `1_W(x+y+h)/γ_W`,
`γ_W = |W|/|B|`, in exact `discNorm442` scaling. -/
noncomputable def discSmooth452 (B W X' T R : Finset G) : ℝ :=
  (∑ x ∈ T, ∑ y ∈ X', ∑ h ∈ R,
      if x + y + h ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
    (((R.card : ℝ)) * ((T.card : ℝ)) * ((X'.card : ℝ)))

theorem injective_add_right452 (h : G) :
    Function.Injective (fun x : G => x + h) := by
  intro a b hab
  have h2 := congrArg (· - h) hab
  simpa using h2

/-- `relCoeff264` of an `h`-translate: factor `conj(χ h)`. -/
theorem relCoeff_image_add452 {T : Finset G} (hT : T.Nonempty) (h : G)
    (χ : AddChar G ℂ) :
    relCoeff264 (T.image fun x => x + h) χ =
      (starRingEnd ℂ) (χ h) * relCoeff264 T χ := by
  obtain ⟨x0, hx0⟩ := hT
  have hTne : T.Nonempty := ⟨x0, hx0⟩
  have hne : (T.image fun x => x + h).Nonempty :=
    ⟨x0 + h, Finset.mem_image.mpr ⟨x0, hx0, rfl⟩⟩
  have hcard : (T.image fun x => x + h).card = T.card :=
    Finset.card_image_of_injective T (injective_add_right452 h)
  calc relCoeff264 (T.image fun x => x + h) χ
      = ((T.card : ℂ))⁻¹ *
          ∑ x ∈ T, (starRingEnd ℂ) (χ (x + h)) := by
        rw [relCoeff264_apply442 hne, hcard,
          Finset.sum_image (fun a _ b _ hab =>
            (injective_add_right452 h) hab)]
    _ = ((T.card : ℂ))⁻¹ *
          ∑ x ∈ T, (starRingEnd ℂ) (χ h) * (starRingEnd ℂ) (χ x) := by
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [AddChar.map_add_eq_mul, map_mul,
          mul_comm ((starRingEnd ℂ) (χ x)) ((starRingEnd ℂ) (χ h))]
    _ = (starRingEnd ℂ) (χ h) * relCoeff264 T χ := by
        rw [relCoeff264_apply442 hTne, ← Finset.mul_sum]
        ring

/-- Smoothed discrepancy = average over `h∈R` of `discNorm442` with
`T` translated by `h`. -/
theorem discSmooth452_eq_avg452 {B W X' T R : Finset G} :
    discSmooth452 B W X' T R =
      (∑ h ∈ R, discNorm442 B W X' (T.image fun x => x + h)) /
        ((R.card : ℝ)) := by
  have hnum : ∀ h : G,
      (∑ x' ∈ T.image (fun x => x + h), ∑ y ∈ X',
          if x' + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) =
        ∑ x ∈ T, ∑ y ∈ X',
          if x + y + h ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0 := by
    intro h
    rw [Finset.sum_image (fun a _ b _ hab =>
      (injective_add_right452 h) hab)]
    refine Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => ?_
    have heq : x + h + y = x + y + h := by abel
    rw [heq]
  have hcard : ∀ h : G, ((T.image fun x => x + h).card : ℝ) = (T.card : ℝ) := by
    intro h
    exact_mod_cast Finset.card_image_of_injective T (injective_add_right452 h)
  have hsum : (∑ h ∈ R, discNorm442 B W X' (T.image fun x => x + h)) =
      ∑ h ∈ R, (∑ x ∈ T, ∑ y ∈ X',
          if x + y + h ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
        (((T.card : ℝ)) * ((X'.card : ℝ))) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    unfold discNorm442
    rw [hnum h, hcard h]
  unfold discSmooth452
  rw [hsum, ← Finset.sum_div]
  conv_rhs => rw [div_div]
  congr 1
  · calc (∑ x ∈ T, ∑ y ∈ X', ∑ h ∈ R,
          if x + y + h ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0)
        = ∑ x ∈ T, ∑ h ∈ R, ∑ y ∈ X',
            if x + y + h ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ h ∈ R, ∑ x ∈ T, ∑ y ∈ X',
            if x + y + h ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0 :=
          Finset.sum_comm
  · ring

/-- **Smoothed Fourier identity** (`discNorm442_eq442` with `ν̂`
weights): `D_ν = (|B|/|G|)·∑χ ν̂(χ)·rel_Wχ·conj(rel_Tχ)·conj(rel_{X'}χ)`. -/
theorem discSmooth452_eq452 {B W X' T R : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hR : R.Nonempty) :
    ((discSmooth452 B W X' T R : ℝ) : ℂ) =
      (((B.card : ℂ) / (Fintype.card G : ℂ))) *
        ∑ χ, nuHat452 R χ * relCoeff264 W χ *
          (starRingEnd ℂ) (relCoeff264 T χ) *
          (starRingEnd ℂ) (relCoeff264 X' χ) := by
  classical
  have hcast : ((discSmooth452 B W X' T R : ℝ) : ℂ) =
      ((R.card : ℂ))⁻¹ *
        ∑ h ∈ R, ((discNorm442 B W X' (T.image fun x => x + h) : ℝ) : ℂ) := by
    rw [discSmooth452_eq_avg452]
    push_cast [Complex.ofReal_div, Complex.ofReal_sum]
    rw [div_eq_mul_inv]
    ring
  have hterm : ∀ h ∈ R,
      ((discNorm442 B W X' (T.image fun x => x + h) : ℝ) : ℂ) =
        (((B.card : ℂ) / (Fintype.card G : ℂ))) *
          ∑ χ, relCoeff264 W χ *
            (χ h * (starRingEnd ℂ) (relCoeff264 T χ)) *
            (starRingEnd ℂ) (relCoeff264 X' χ) := by
    intro h _
    obtain ⟨x0, hx0⟩ := hT
    have hTne : T.Nonempty := ⟨x0, hx0⟩
    have hne : (T.image fun x => x + h).Nonempty :=
      ⟨x0 + h, Finset.mem_image.mpr ⟨x0, hx0, rfl⟩⟩
    rw [discNorm442_eq442 hB hW hX' hne]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [relCoeff_image_add452 hTne h χ]
    have hconj : (starRingEnd ℂ)
        ((starRingEnd ℂ) (χ h) * relCoeff264 T χ) =
        χ h * (starRingEnd ℂ) (relCoeff264 T χ) := by simp [map_mul]
    rw [hconj]
  calc ((discSmooth452 B W X' T R : ℝ) : ℂ)
      = ((R.card : ℂ))⁻¹ *
          ∑ h ∈ R, ((discNorm442 B W X' (T.image fun x => x + h) : ℝ) : ℂ) :=
        hcast
    _ = ((R.card : ℂ))⁻¹ *
          ∑ h ∈ R, (((B.card : ℂ) / (Fintype.card G : ℂ))) *
            ∑ χ, relCoeff264 W χ *
              (χ h * (starRingEnd ℂ) (relCoeff264 T χ)) *
              (starRingEnd ℂ) (relCoeff264 X' χ) := by
        congr 1
        exact Finset.sum_congr rfl hterm
    _ = (((B.card : ℂ) / (Fintype.card G : ℂ))) *
          (((R.card : ℂ))⁻¹ *
            ∑ χ, ∑ h ∈ R, relCoeff264 W χ *
              (χ h * (starRingEnd ℂ) (relCoeff264 T χ)) *
              (starRingEnd ℂ) (relCoeff264 X' χ)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        ring
    _ = (((B.card : ℂ) / (Fintype.card G : ℂ))) *
          ∑ χ, nuHat452 R χ * relCoeff264 W χ *
            (starRingEnd ℂ) (relCoeff264 T χ) *
            (starRingEnd ℂ) (relCoeff264 X' χ) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        have hfact : (∑ h ∈ R, relCoeff264 W χ *
              (χ h * (starRingEnd ℂ) (relCoeff264 T χ)) *
              (starRingEnd ℂ) (relCoeff264 X' χ)) =
            (relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
              (starRingEnd ℂ) (relCoeff264 X' χ)) * ∑ h ∈ R, χ h := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => by ring
        rw [hfact]
        unfold nuHat452
        ring

/-- Weighted out-of-span sum for smoothing measure `R`. -/
noncomputable def outSumSmooth452 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (R W X' T : Finset G) : ℂ :=
  ∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
    nuHat452 R χ * term448 W X' T χ

/-- **Transversal split:** in-span terms killed exactly,
`D_ν = (|B|/|G|)(1 + ∑_{χ∉spanΓ} ν̂(χ)·term448 χ)`. -/
theorem discSmooth_trans452_eq452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) :
    ((discSmooth452 B W X' T (trans452 γ) : ℝ) : ℂ) =
      (((B.card : ℂ) / (Fintype.card G : ℂ))) *
        (1 + outSumSmooth452 γ (trans452 γ) W X' T) := by
  classical
  rw [discSmooth452_eq452 hB hW hX' hT (trans452_nonempty452 γ)]
  congr 1
  have hterm : ∀ χ : AddChar G ℂ,
      nuHat452 (trans452 γ) χ * relCoeff264 W χ *
          (starRingEnd ℂ) (relCoeff264 T χ) *
          (starRingEnd ℂ) (relCoeff264 X' χ) =
        nuHat452 (trans452 γ) χ * term448 W X' T χ := by
    intro χ
    rw [term448_eq448]
    ring
  have hpart : (∑ χ ∈ Finset.univ.filter
        (fun χ : AddChar G ℂ => χ ∈ spanChars268 γ),
          nuHat452 (trans452 γ) χ * term448 W X' T χ) +
        outSumSmooth452 γ (trans452 γ) W X' T =
      ∑ χ, nuHat452 (trans452 γ) χ * term448 W X' T χ := by
    unfold outSumSmooth452
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun χ : AddChar G ℂ => χ ∈ spanChars268 γ)
      (fun χ => nuHat452 (trans452 γ) χ * term448 W X' T χ)]
  have h0span : (0 : AddChar G ℂ) ∈ spanChars268 γ := by
    rw [mem_spanChars268]
    intro y _hy
    simp
  have hspan : (∑ χ ∈ Finset.univ.filter
        (fun χ : AddChar G ℂ => χ ∈ spanChars268 γ),
          nuHat452 (trans452 γ) χ * term448 W X' T χ) = 1 := by
    have hfilter : Finset.univ.filter
        (fun χ : AddChar G ℂ => χ ∈ spanChars268 γ) = spanChars268 γ := by
      ext χ
      simp [spanChars268]
    rw [hfilter]
    have herase : (∑ χ ∈ (spanChars268 γ).erase 0,
        nuHat452 (trans452 γ) χ * term448 W X' T χ) = 0 := by
      refine Finset.sum_eq_zero fun χ hχ => ?_
      have hχ0 : χ ≠ 0 := (Finset.mem_erase.mp hχ).1
      have hχspan : χ ∈ spanChars268 γ := (Finset.mem_erase.mp hχ).2
      rw [nuHat_trans452_eq_zero452 hχspan hχ0, zero_mul]
    have h2 : nuHat452 (trans452 γ) 0 * term448 W X' T 0 +
          (∑ χ ∈ (spanChars268 γ).erase 0,
            nuHat452 (trans452 γ) χ * term448 W X' T χ) =
        ∑ χ ∈ spanChars268 γ,
          nuHat452 (trans452 γ) χ * term448 W X' T χ :=
      Finset.add_sum_erase _ _ h0span
    rw [herase, add_zero] at h2
    rw [← h2]
    simp [nuHat_trans452_zero452, term448, relCoeff264_zero hW,
      relCoeff264_zero hT, relCoeff264_zero hX']
  calc (∑ χ, nuHat452 (trans452 γ) χ * relCoeff264 W χ *
          (starRingEnd ℂ) (relCoeff264 T χ) *
          (starRingEnd ℂ) (relCoeff264 X' χ))
      = ∑ χ, nuHat452 (trans452 γ) χ * term448 W X' T χ :=
        Finset.sum_congr rfl fun χ _ => hterm χ
    _ = 1 + outSumSmooth452 γ (trans452 γ) W X' T := by
        linear_combination -hpart + hspan

/-- **Obstruction:** a transversal inside `Bohr(Γ,ρ)` forces
`Bohr(Γ,ρ) = G` (Bohr is `H`-periodic and meets every `H`-coset). -/
theorem transversal_subset_bohr452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} (hsub : trans452 γ ⊆ bohrSet (Finset.univ.image γ) ρ) :
    bohrSet (Finset.univ.image γ) ρ = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  set q := QuotientAddGroup.mk' (coordKerSubgroup γ) x with hqdef
  have hr : Quotient.out q ∈ trans452 γ := by
    unfold trans452
    exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
  have hrB := hsub hr
  have hmk : QuotientAddGroup.mk' (coordKerSubgroup γ)
      (Quotient.out q) = q := Quotient.out_eq q
  have heq : QuotientAddGroup.mk' (coordKerSubgroup γ) x =
      QuotientAddGroup.mk' (coordKerSubgroup γ) (Quotient.out q) := by
    rw [hqdef, hmk]
  have h2 := QuotientAddGroup.eq.mp heq
  have h3 := (coordKerSubgroup γ).neg_mem h2
  have h4 : -Quotient.out q + x ∈ coordKerSubgroup γ := by simpa using h3
  have hdiff : x - Quotient.out q ∈ coordKerSubgroup γ := by
    have heq2 : x - Quotient.out q = -Quotient.out q + x := by abel
    rwa [heq2]
  have hxe : x = Quotient.out q + (x - Quotient.out q) := by abel
  rw [hxe]
  exact (bohrSet_add_mem_iff452 hdiff).mpr hrB

/-- Corollary: if `Bohr(Γ,ρ) ≠ G` (e.g. `|Bohr| < |G|` in the intended
regime), no transversal is contained in the Bohr set — sampling
defect on a Bohr sample cannot control transversal reps. -/
theorem not_transversal_subset_bohr452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} (hBne : bohrSet (Finset.univ.image γ) ρ ≠ Finset.univ) :
    ¬ trans452 γ ⊆ bohrSet (Finset.univ.image γ) ρ :=
  fun hsub => hBne (transversal_subset_bohr452 hsub)

/-! ## §5. Deviation of the smoothed discrepancy -/

/-- Norm identity: `‖outSumSmooth(trans)‖ =
(|G|/|B|)·|D_ν − |B|/|G||`. -/
theorem norm_outSumSmooth452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) :
    ‖outSumSmooth452 γ (trans452 γ) W X' T‖ =
      ((Fintype.card G : ℝ) / (B.card : ℝ)) *
        |discSmooth452 B W X' T (trans452 γ) -
          (B.card : ℝ) / (Fintype.card G : ℝ)| := by
  classical
  have hBc : ((B.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hB).ne'
  have hNc : ((Fintype.card G : ℂ)) ≠ 0 :=
    by exact_mod_cast Fintype.card_ne_zero
  have heq := discSmooth_trans452_eq452 (γ := γ) hB hW hX' hT
  have hout : outSumSmooth452 γ (trans452 γ) W X' T =
      (((Fintype.card G : ℂ)) / ((B.card : ℂ))) *
        (((discSmooth452 B W X' T (trans452 γ) : ℝ) : ℂ) -
          (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) := by
    have h1 : (1 : ℂ) + outSumSmooth452 γ (trans452 γ) W X' T =
        (((Fintype.card G : ℂ)) / ((B.card : ℂ))) *
          ((discSmooth452 B W X' T (trans452 γ) : ℝ) : ℂ) := by
      rw [heq]
      field_simp [hBc, hNc]
    calc outSumSmooth452 γ (trans452 γ) W X' T
        = (1 + outSumSmooth452 γ (trans452 γ) W X' T) - 1 := by ring
      _ = (((Fintype.card G : ℂ)) / ((B.card : ℂ))) *
            (((discSmooth452 B W X' T (trans452 γ) : ℝ) : ℂ) -
              (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) := by
          rw [h1]
          field_simp [hBc, hNc]
  rw [hout, norm_mul]
  have hpre : ‖((Fintype.card G : ℂ)) / ((B.card : ℂ))‖ =
      (Fintype.card G : ℝ) / (B.card : ℝ) := by simp
  have hsub : (((discSmooth452 B W X' T (trans452 γ) : ℝ) : ℂ) -
        (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) =
      (((discSmooth452 B W X' T (trans452 γ) -
        (B.card : ℝ) / (Fintype.card G : ℝ) : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [hpre, hsub, Complex.norm_real, Real.norm_eq_abs]

/-- Real triangle step: deviation `ε` of `D` and defect `Δ` give
deviation `≥ ε−Δ` of `D_ν`. -/
theorem smoothDev_lower452 {Dν D b ε Δ : ℝ}
    (hDev : ε ≤ |D - b|) (hdef : |Dν - D| ≤ Δ) : ε - Δ ≤ |Dν - b| := by
  have htri : |D - b| ≤ |Dν - b| + |D - Dν| := by
    have heq : D - b = (Dν - b) + (D - Dν) := by ring
    rw [heq]
    exact abs_add_le _ _
  rw [abs_sub_comm D Dν] at htri
  linarith

/-- **Smoothed out-of-span lower bound** (conditional on the defect
hypothesis `hdef`, which §4b shows sampling cannot supply for a
transversal): `(|G|/|B|)(ε−Δ) ≤ ‖outSumSmooth452(trans)‖`. -/
theorem outSumSmooth452_lower452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) {ε Δ : ℝ}
    (hDev : ε ≤ |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)|)
    (hdef : |discSmooth452 B W X' T (trans452 γ) - discNorm442 B W X' T| ≤ Δ) :
    ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε - Δ) ≤
      ‖outSumSmooth452 γ (trans452 γ) W X' T‖ := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  rw [norm_outSumSmooth452 hB hW hX' hT]
  exact mul_le_mul_of_nonneg_left
    (smoothDev_lower452 hDev hdef) (div_nonneg hNpos.le hBpos.le)

/-! ## §6. Coset route: generalised in-span bound and decomposition -/

/-- **Generalised in-span bound** (Sub449 `inSum_norm_le448` proof for
an arbitrary coefficient `a`): pointwise `‖aχ‖≤η` on `spanΓ∖{0}`
implies `‖∑_{span∖0} conj(rel_Tχ·rel_{X'}χ)·aχ‖ ≤ η|G|/√(|T||X'|)`. -/
theorem inSum_gen452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {X' T : Finset G} (hX' : X'.Nonempty) (hT : T.Nonempty)
    {a : AddChar G ℂ → ℂ} {η : ℝ} (hη : 0 ≤ η)
    (ha : ∀ χ ∈ spanChars268 γ, χ ≠ 0 → ‖a χ‖ ≤ η) :
    ‖∑ χ ∈ (spanChars268 γ).erase 0,
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) * a χ‖ ≤
      η * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  have hterm : ∀ χ ∈ (spanChars268 γ).erase 0,
      ‖(starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) * a χ‖ ≤
        η * (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by
    intro χ hχ
    have hχ0 : χ ≠ 0 := (Finset.mem_erase.mp hχ).1
    have hχspan : χ ∈ spanChars268 γ := (Finset.mem_erase.mp hχ).2
    have hle := ha χ hχspan hχ0
    rw [norm_mul, Complex.norm_conj, norm_mul]
    calc ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖ * ‖a χ‖
        = (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) * ‖a χ‖ := by ring
      _ ≤ (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) * η :=
          mul_le_mul_of_nonneg_left hle
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = η * (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by ring
  have hmass : (∑ χ ∈ (spanChars268 γ).erase 0,
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
      (Fintype.card G : ℝ) / Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.erase_subset 0 _).trans (Finset.subset_univ _))
      (fun χ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (sum_norm_mul_norm_fourier_le hT hX')
  calc ‖∑ χ ∈ (spanChars268 γ).erase 0,
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) * a χ‖
      ≤ ∑ χ ∈ (spanChars268 γ).erase 0,
          ‖(starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) * a χ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ χ ∈ (spanChars268 γ).erase 0,
          η * (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) :=
        Finset.sum_le_sum hterm
    _ = η * (∑ χ ∈ (spanChars268 γ).erase 0,
          ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by
        rw [Finset.mul_sum]
    _ ≤ η * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hmass hη

/-- **Deviation decomposition on span:** `rel_W = (rel_W − rel_B) + rel_B`.
Coset equidistribution of `W` relative to `B` is a bound on the first
summand (`‖rel_Wχ − rel_Bχ‖≤η`, at `χ=γ_i` both `≈1`); the second
summand is not controlled by equidistribution alone. -/
theorem inSum_decomp452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T : Finset G} :
    inSum448 γ W X' T =
      (∑ χ ∈ (spanChars268 γ).erase 0,
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          (relCoeff264 W χ - relCoeff264 B χ)) +
      (∑ χ ∈ (spanChars268 γ).erase 0,
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 B χ) := by
  unfold inSum448 term448
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun χ _ => by ring

/-- Deviation part bound: `‖rel_Wχ − rel_Bχ‖≤η` on `spanΓ∖{0}` bounds
the first summand of `inSum_decomp452` by `η|G|/√(|T||X'|)`. -/
theorem inSum_coset_dev452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T : Finset G} (hX' : X'.Nonempty) (hT : T.Nonempty)
    {η : ℝ} (hη : 0 ≤ η)
    (hdev : ∀ χ ∈ spanChars268 γ, χ ≠ 0 →
      ‖relCoeff264 W χ - relCoeff264 B χ‖ ≤ η) :
    ‖∑ χ ∈ (spanChars268 γ).erase 0,
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          (relCoeff264 W χ - relCoeff264 B χ)‖ ≤
      η * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) :=
  inSum_gen452 hX' hT hη hdev

/-- **Conditional `inSum_coset452`** (Sub449 route): *if* the pointwise
bound `‖rel_Wχ‖≤η` held on `spanΓ∖{0}`, then
`‖inSum448‖ ≤ η|G|/√(|T||X'|)`.  Hypothesis false for `γ_i` when
`W⊆Bohr` and `η<1−ρ` (`not_pointwise_fourier452`); recorded so the
level/rank arithmetic of §8 has a precise conditional target. -/
theorem inSum_coset452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) {η : ℝ} (hη : 0 ≤ η)
    (hpoint : ∀ χ ∈ spanChars268 γ, χ ≠ 0 → ‖relCoeff264 W χ‖ ≤ η) :
    ‖inSum448 γ W X' T‖ ≤
      η * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) :=
  inSum_norm_le448 hW hX' hT hη hpoint

/-- Conditional assembly via Sub449 `outspan448_core`: deviation +
pointwise `η` with `η|G|/√(|T||X'|) ≤ (|G|/|B|)(ε/2)` give
`hOut` at `ε/2`.  (Usable only where the pointwise hypothesis is
available; in the Bohr regime it is not, §3.) -/
theorem outspan452_of_coset452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) {W X' T : Finset G} (hW : W.Nonempty)
    (hX' : X'.Nonempty) (hT : T.Nonempty) {ε η : ℝ} (hε : 0 ≤ ε)
    (hη : 0 ≤ η)
    (hDev : ε ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hpoint : ∀ χ ∈ spanChars268 γ, χ ≠ 0 → ‖relCoeff264 W χ‖ ≤ η)
    (hηle : η * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2)) :
    ((Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2) ≤
      ‖outSum448 γ W X' T‖ :=
  outspan448_core hρ hW hX' hT hε hDev
    (le_trans (inSum_coset452 hW hX' hT hη hpoint) hηle)

/-- Density form of the level condition:
`√(α·δB) ≤ √(|T||X'|)/|B|` from `α≤|X'|/|B|`, `δB≤|T|/|B|`. -/
theorem sqrt_card_div452_ge {B X' T : Finset G} {α δB : ℝ}
    (hBpos : (0 : ℝ) < (B.card : ℝ))
    (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δB)
    (hαdens : α ≤ (X'.card : ℝ) / (B.card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) / (B.card : ℝ)) :
    Real.sqrt (α * δB) ≤
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) / (B.card : ℝ) := by
  have hαB : α * (B.card : ℝ) ≤ (X'.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hαdens
  have hδB' : δB * (B.card : ℝ) ≤ (T.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hδdens
  have hX'pos : (0 : ℝ) ≤ (X'.card : ℝ) := by positivity
  have hprod : (α * δB) * (B.card : ℝ) ^ 2 ≤
      (T.card : ℝ) * (X'.card : ℝ) := by
    calc (α * δB) * (B.card : ℝ) ^ 2
        = (δB * (B.card : ℝ)) * (α * (B.card : ℝ)) := by ring
      _ ≤ (T.card : ℝ) * (X'.card : ℝ) :=
          mul_le_mul hδB' hαB (mul_nonneg hα0 hBpos.le)
            (by positivity)
  rw [le_div_iff₀ hBpos]
  calc Real.sqrt (α * δB) * (B.card : ℝ)
      = Real.sqrt ((α * δB) * (B.card : ℝ) ^ 2) := by
        rw [Real.sqrt_mul (mul_nonneg hα0 hδ0), Real.sqrt_sq hBpos.le]
    _ ≤ Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) :=
        Real.sqrt_le_sqrt hprod

/-- **Level choice:** for any `C_γ>0` and target `t>0` some `s` has
`C_γ·2^{−s} ≤ t` (Archimedean, via Sub449 `exists_pow_inv_lt448`).
Applied at `t=(ε/2)√(α·δB)` this is the `s` the conditional route
needs; `s=O(log(1/t))` in particular `s=O(H)` under
`t ≥ exp(−O(H))`-type parameter bounds (not formalised here). -/
theorem exists_level452 {Cγ t : ℝ} (hC : 0 < Cγ) (ht : 0 < t) :
    ∃ s : ℕ, Cγ * (((2 : ℝ) ^ s)⁻¹) ≤ t := by
  obtain ⟨s, hs⟩ := exists_pow_inv_lt448 (show (0 : ℝ) < t / Cγ from
    div_pos ht hC)
  refine ⟨s, ?_⟩
  have h := mul_le_mul_of_nonneg_left hs.le hC.le
  calc Cγ * (((2 : ℝ) ^ s)⁻¹)
      ≤ Cγ * (t / Cγ) := h
    _ = t := by
        rw [mul_comm Cγ (t / Cγ), div_mul_cancel₀ t hC.ne']

/-! ## §7. Weighted extraction from the smoothed out-of-span sum -/

/-- Extraction from a weighted out-of-span lower bound: some
`χ∉spanΓ` has `ε'²(|T||X'|) ≤ |B|²‖rel_Wχ‖²`.  Proof:
`scalar_exists_of_mass442` with `aχ = ν̂(χ)·rel_Wχ`, then
`‖ν̂(χ)‖≤1`.  This is the corrected `hOut` consumption: the
transversal weights need not be undone. -/
theorem exists_large_smooth452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T R : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hR : R.Nonempty) {ε' : ℝ} (hε' : 0 ≤ ε')
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hOutSm : ((Fintype.card G : ℝ) / (B.card : ℝ)) * ε' ≤
      ‖outSumSmooth452 γ R W X' T‖) :
    ∃ χ : AddChar G ℂ, χ ∉ spanChars268 γ ∧
      ε' ^ 2 * (((T.card : ℝ)) * ((X'.card : ℝ))) ≤
        ((B.card : ℝ)) ^ 2 * ‖relCoeff264 W χ‖ ^ 2 := by
  classical
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hMass : (∑ χ ∈ Finset.univ.filter
        (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
      (Fintype.card G : ℝ) / Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) ?_) ?_
    · intro χ _ _
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact sum_norm_mul_norm_fourier_le hT hX'
  have heq : outSumSmooth452 γ R W X' T =
      ∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          (nuHat452 R χ * relCoeff264 W χ) := by
    unfold outSumSmooth452 term448
    refine Finset.sum_congr rfl fun χ _ => by ring
  have hOut' : ((Fintype.card G : ℝ) / (B.card : ℝ)) * ε' ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          (nuHat452 R χ * relCoeff264 W χ)‖ := by
    rwa [heq] at hOutSm
  obtain ⟨χ, hχs, hχbound⟩ := scalar_exists_of_mass442 hsout
    (mul_nonneg (div_nonneg hNpos.le hBpos.le) hε') hOut' hMass
  have hχout : χ ∉ spanChars268 γ := (Finset.mem_filter.mp hχs).2
  refine ⟨χ, hχout, ?_⟩
  have hnormle : ‖nuHat452 R χ * relCoeff264 W χ‖ ≤
      ‖relCoeff264 W χ‖ := by
    rw [norm_mul]
    calc ‖nuHat452 R χ‖ * ‖relCoeff264 W χ‖
        ≤ 1 * ‖relCoeff264 W χ‖ :=
          mul_le_mul_of_nonneg_right (nuHat452_norm_le_one452 hR χ)
            (norm_nonneg _)
      _ = ‖relCoeff264 W χ‖ := one_mul _
  have hsq : (((Fintype.card G : ℝ) / (B.card : ℝ)) * ε') ^ 2 ≤
      ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ^ 2 *
        ‖relCoeff264 W χ‖ ^ 2 := by
    refine le_trans hχbound ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hnormle 2
  exact mul_bound_of_mass442 hNpos hBpos hTpos hX'pos hsq

/-- **`cor452_of_smooth452`:** Sub446 `cor442_proved` conclusion from
a weighted smoothed out-of-span bound at level `ε'`
(`τE = min ‖rel_Wχ‖ (1/4)`, `min(ε'²αδB,1/16) ≤ τE²`, `χ` active). -/
theorem cor452_of_smooth452 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T R : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hR : R.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    {α δB ε' : ℝ} (hα : 0 < α) (hε' : 0 < ε') (hδB : 0 < δB)
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hOutSm : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * ε' ≤
      ‖outSumSmooth452 γ R W X' T‖) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min (ε' ^ 2 * α * δB) (1 / 16) ≤ τE ^ 2 ∧
      W.Nonempty ∧ W ⊆ bohrSet (Finset.univ.image γ) ρ := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  obtain ⟨χ, hχout, hmul⟩ := exists_large_smooth452 hBne hW hX' hT hR
    hε'.le hsout hOutSm
  have hact : ∃ y ∈ coordKer γ, χ y ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    exact hχout (mem_spanChars268.mpr hcon)
  have hαB : α * (B.card : ℝ) ≤ (X'.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hX'dens
  have hδB' : δB * (B.card : ℝ) ≤ (T.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hδdens
  have hprod : (α * (B.card : ℝ)) * (δB * (B.card : ℝ)) ≤
      (X'.card : ℝ) * (T.card : ℝ) :=
    mul_le_mul hαB hδB' (mul_nonneg hδB.le hBpos.le) hX'pos.le
  have hprodε : (ε' ^ 2 * α * δB) * (B.card : ℝ) ^ 2 ≤
      ε' ^ 2 * ((T.card : ℝ) * (X'.card : ℝ)) := by
    calc (ε' ^ 2 * α * δB) * (B.card : ℝ) ^ 2
        = ε' ^ 2 * ((α * (B.card : ℝ)) * (δB * (B.card : ℝ))) := by ring
      _ ≤ ε' ^ 2 * ((X'.card : ℝ) * (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg ε')
      _ = ε' ^ 2 * ((T.card : ℝ) * (X'.card : ℝ)) := by ring
  have hrelbound : ε' ^ 2 * α * δB ≤ ‖relCoeff264 W χ‖ ^ 2 := by
    have hle : (ε' ^ 2 * α * δB) * (B.card : ℝ) ^ 2 ≤
        ‖relCoeff264 W χ‖ ^ 2 * (B.card : ℝ) ^ 2 := by
      refine le_trans hprodε ?_
      calc ε' ^ 2 * ((T.card : ℝ) * (X'.card : ℝ))
          ≤ (B.card : ℝ) ^ 2 * ‖relCoeff264 W χ‖ ^ 2 := hmul
        _ = ‖relCoeff264 W χ‖ ^ 2 * (B.card : ℝ) ^ 2 := by ring
    exact (mul_le_mul_iff_left₀ (pow_pos hBpos 2)).mp hle
  have hpos2 : (0 : ℝ) < ε' ^ 2 * α * δB :=
    mul_pos (mul_pos (pow_pos hε' 2) hα) hδB
  have hrelpos : 0 < ‖relCoeff264 W χ‖ := by
    by_contra hc
    push_neg at hc
    have hz : ‖relCoeff264 W χ‖ = 0 := le_antisymm hc (norm_nonneg _)
    rw [hz] at hrelbound
    simp at hrelbound
    linarith
  refine ⟨χ, min ‖relCoeff264 W χ‖ (1 / 4), hact,
    lt_min hrelpos (by norm_num), min_le_right _ _, min_le_left _ _, ?_,
    hW, hWsub⟩
  rcases le_total ‖relCoeff264 W χ‖ (1 / 4 : ℝ) with hle | hle
  · rw [min_eq_left hle]
    exact le_trans (min_le_left _ _) hrelbound
  · rw [min_eq_right hle]
    calc min (ε' ^ 2 * α * δB) (1 / 16 : ℝ) ≤ 1 / 16 := min_le_right _ _
      _ = (1 / 4 : ℝ) ^ 2 := by norm_num

/-- **Main conditional theorem `cor452_of_smoothDev452`:** transversal
smoothing + original deviation `ε₀` + defect `|D_ν−D|≤Δ<ε₀` give the
Sub446 extraction at level `ε₀−Δ`.  The defect hypothesis is the
isolated gap (§4b obstruction). -/
theorem cor452_of_smoothDev452 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    {α δB ε₀ Δ : ℝ} (hα : 0 < α) (hδB : 0 < δB) (hΔε : Δ < ε₀)
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : ε₀ ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hdef : |discSmooth452 (bohrSet (Finset.univ.image γ) ρ) W X' T
        (trans452 γ) -
      discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T| ≤ Δ) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min ((ε₀ - Δ) ^ 2 * α * δB) (1 / 16) ≤ τE ^ 2 ∧
      W.Nonempty ∧ W ⊆ bohrSet (Finset.univ.image γ) ρ := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hε' : (0 : ℝ) < ε₀ - Δ := by linarith
  have hOutSm : ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε₀ - Δ) ≤
      ‖outSumSmooth452 γ (trans452 γ) W X' T‖ :=
    outSumSmooth452_lower452 hBne hW hX' hT hDev hdef
  exact cor452_of_smooth452 hρ0 hW hX' hT (trans452_nonempty452 γ)
    hWsub hα hε' hδB hX'dens hδdens hsout hOutSm

/-! ## §8. Rank / level arithmetic (`Dexp452`) -/

/-- Sub317 budget at `C0 = C0268`: `Dexp = C0268·p·kk²·log(2K)/epsp²+1`
(the quantity `Dexp452` in `SamplerDefect448` at `p=2,kk=1`). -/
noncomputable def Dexp452 (p kk K epsp : ℝ) : ℝ :=
  C0268 * p * kk ^ 2 * Real.log (2 * K) / epsp ^ 2 + 1

/-- Budget bound: `p≤P`, `kk≤KK`, `log(2K)≤L`, `epsp ≥ exp(−E)`
imply `Dexp452 ≤ C0268·P·KK²·L·exp(2E)+1`. -/
theorem Dexp452_le452 {p kk K epsp P KK L E : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ P) (hkk0 : 0 ≤ kk) (hkk : kk ≤ KK)
    (hK1 : 1 ≤ K) (hlog : Real.log (2 * K) ≤ L) (hL0 : 0 ≤ L)
    (hepsp : Real.exp (-E) ≤ epsp) (hepsp0 : 0 < epsp) :
    Dexp452 p kk K epsp ≤
      C0268 * P * KK ^ 2 * L * Real.exp (2 * E) + 1 := by
  have hlognn : 0 ≤ Real.log (2 * K) :=
    Real.log_nonneg (by linarith)
  have hP0 : 0 ≤ P := le_trans hp0 hp
  have hKK0 : 0 ≤ KK := le_trans hkk0 hkk
  have hinv1 : (1 : ℝ) / epsp ≤ Real.exp E := by
    rw [div_le_iff₀ hepsp0]
    have hge : Real.exp E * Real.exp (-E) ≤ Real.exp E * epsp :=
      mul_le_mul_of_nonneg_left hepsp (Real.exp_pos E).le
    rw [← Real.exp_add] at hge
    simpa using hge
  have hinv : (1 : ℝ) / epsp ^ 2 ≤ Real.exp (2 * E) := by
    have hsq : ((1 : ℝ) / epsp) ^ 2 ≤ (Real.exp E) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv1 2
    have heq1 : (1 : ℝ) / epsp ^ 2 = ((1 : ℝ) / epsp) ^ 2 := by
      rw [div_pow, one_pow]
    have heq2 : (Real.exp E) ^ 2 = Real.exp (2 * E) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    exact heq1.le.trans (hsq.trans heq2.le)
  have hnum : C0268 * p * kk ^ 2 * Real.log (2 * K) ≤
      C0268 * P * KK ^ 2 * L := by
    have step1 : p * kk ^ 2 * Real.log (2 * K) ≤ P * KK ^ 2 * L :=
      mul_le_mul
        (mul_le_mul hp (pow_le_pow_left₀ hkk0 hkk 2) (by positivity) hP0)
        hlog hlognn (by positivity)
    calc C0268 * p * kk ^ 2 * Real.log (2 * K)
        = C0268 * (p * kk ^ 2 * Real.log (2 * K)) := by ring
      _ ≤ C0268 * (P * KK ^ 2 * L) :=
          mul_le_mul_of_nonneg_left step1 C0268_pos268.le
      _ = C0268 * P * KK ^ 2 * L := by ring
  have hprodnn : 0 ≤ C0268 * P * KK ^ 2 * L :=
    mul_nonneg (mul_nonneg (mul_nonneg C0268_pos268.le hP0)
      (pow_nonneg hKK0 2)) hL0
  have hdiv : C0268 * p * kk ^ 2 * Real.log (2 * K) / epsp ^ 2 ≤
      C0268 * P * KK ^ 2 * L * Real.exp (2 * E) := by
    calc C0268 * p * kk ^ 2 * Real.log (2 * K) / epsp ^ 2
        = (C0268 * p * kk ^ 2 * Real.log (2 * K)) * ((1 : ℝ) / epsp ^ 2) := by
          rw [div_eq_mul_one_div]
      _ ≤ (C0268 * P * KK ^ 2 * L) * Real.exp (2 * E) :=
          mul_le_mul hnum hinv (by positivity) hprodnn
      _ = C0268 * P * KK ^ 2 * L * Real.exp (2 * E) := by ring
  unfold Dexp452
  linarith [hdiv]

/-- Log-volume form: `log(steps·Dexp452) ≤
log steps + log(C0268·P·KK²·L+1) + 2E` under the `Dexp452_le452`
hypotheses and `E≥0`.  With `E=O(H²)`, `steps, P, KK, L = poly(k,H)`,
this is `O(H²)+O(log k)`, hence `≤ C·k¹³H⁹` for large `C`
(`H_sq_le452`); only the logarithm of the rank `exp(O(H²))·poly`
enters the volume. -/
theorem log_rank452_le452 {p kk K epsp P KK L E steps : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ P) (hkk0 : 0 ≤ kk) (hkk : kk ≤ KK)
    (hK1 : 1 ≤ K) (hlog : Real.log (2 * K) ≤ L) (hL0 : 0 ≤ L)
    (hepsp : Real.exp (-E) ≤ epsp) (hepsp0 : 0 < epsp) (hE0 : 0 ≤ E)
    (hsteps : 0 < steps) :
    Real.log (steps * Dexp452 p kk K epsp) ≤
      Real.log steps + Real.log (C0268 * P * KK ^ 2 * L + 1) + 2 * E := by
  have hP0 : 0 ≤ P := le_trans hp0 hp
  have hKK0 : 0 ≤ KK := le_trans hkk0 hkk
  have ha0 : 0 ≤ C0268 * P * KK ^ 2 * L :=
    mul_nonneg (mul_nonneg (mul_nonneg C0268_pos268.le hP0)
      (pow_nonneg hKK0 2)) hL0
  have hD := Dexp452_le452 hp0 hp hkk0 hkk hK1 hlog hL0 hepsp hepsp0
  have hexp1 : (1 : ℝ) ≤ Real.exp (2 * E) :=
    Real.one_le_exp_iff.mpr (by linarith)
  have hle2 : C0268 * P * KK ^ 2 * L * Real.exp (2 * E) + 1 ≤
      (C0268 * P * KK ^ 2 * L + 1) * Real.exp (2 * E) := by
    have hexp_eq : (C0268 * P * KK ^ 2 * L + 1) * Real.exp (2 * E) =
        C0268 * P * KK ^ 2 * L * Real.exp (2 * E) + Real.exp (2 * E) := by
      ring
    rw [hexp_eq]
    linarith [hexp1]
  have hDpos : 0 < Dexp452 p kk K epsp := by
    unfold Dexp452
    have hlognn : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
    have hnn : 0 ≤ C0268 * p * kk ^ 2 * Real.log (2 * K) / epsp ^ 2 :=
      div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg C0268_pos268.le hp0)
          (pow_nonneg hkk0 2)) hlognn)
        (pow_nonneg hepsp0.le 2)
    linarith
  have hlogle : Real.log (Dexp452 p kk K epsp) ≤
      Real.log ((C0268 * P * KK ^ 2 * L + 1) * Real.exp (2 * E)) :=
    Real.log_le_log hDpos (le_trans hD hle2)
  have hlogeq : Real.log ((C0268 * P * KK ^ 2 * L + 1) * Real.exp (2 * E)) =
      Real.log (C0268 * P * KK ^ 2 * L + 1) + 2 * E := by
    rw [Real.log_mul (by positivity : (C0268 * P * KK ^ 2 * L + 1) ≠ 0)
      (Real.exp_ne_zero _), Real.log_exp]
  calc Real.log (steps * Dexp452 p kk K epsp)
      = Real.log steps + Real.log (Dexp452 p kk K epsp) :=
        Real.log_mul hsteps.ne' hDpos.ne'
    _ ≤ Real.log steps +
          Real.log ((C0268 * P * KK ^ 2 * L + 1) * Real.exp (2 * E)) := by
        linarith [hlogle]
    _ = Real.log steps + Real.log (C0268 * P * KK ^ 2 * L + 1) + 2 * E := by
        rw [hlogeq]
        ring

/-- `H² ≤ k¹³·H⁹` for `k,H ≥ 1` (the final ledger comparison). -/
theorem H_sq_le452 {k H : ℕ} (hk : 1 ≤ k) (hH : 1 ≤ H) :
    (H : ℝ) ^ 2 ≤ (k : ℝ) ^ 13 * (H : ℝ) ^ 9 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hHR : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have h1 : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 9 :=
    pow_le_pow_right₀ hHR (by norm_num)
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 13 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hkR 13
    simpa using h
  calc (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 9 := h1
    _ = 1 * (H : ℝ) ^ 9 := by ring
    _ ≤ (k : ℝ) ^ 13 * (H : ℝ) ^ 9 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)

end Erdos787Analytic.Sub453Coset

#print axioms Erdos787Analytic.Sub453Coset.nuHat_trans452_eq_zero452
#print axioms Erdos787Analytic.Sub453Coset.discSmooth452_eq452
#print axioms Erdos787Analytic.Sub453Coset.discSmooth_trans452_eq452
#print axioms Erdos787Analytic.Sub453Coset.transversal_subset_bohr452
#print axioms Erdos787Analytic.Sub453Coset.not_pointwise_fourier452
#print axioms Erdos787Analytic.Sub453Coset.inSum_coset_dev452
#print axioms Erdos787Analytic.Sub453Coset.cor452_of_smoothDev452
#print axioms Erdos787Analytic.Sub453Coset.log_rank452_le452
