import Erdos787Analytic.Sub350DblEta
import Erdos787Analytic.Sub326DblEta
import Erdos787Analytic.Sub344EtaFit
import Erdos787Analytic.Sub330M1aResid

/-!
# Sub276: remaining conjuncts of `hDblEta270_discharge275_repaired`

Scratch only: `C:\Temp\opencode\sub276_dbleta2.lean` (+ report
`C:\Temp\opencode\sub276_dbleta2.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub276_dbleta2.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub355DblEta2`.

Target: the inputs left open by Sub350 `hDblEta270_discharge275_repaired`
(Sub350DblEta.lean:573-640): (aB/aC density exponents), `|Bδ| ≤ |G|/17`,
the η-fit at `Dpar275`, and `hlog` for strong-Pof; Δ-rank is supplied at
consumption by `h85_package271`'s rank clause (Sub330:547).

## What is proved here

* §1 Bohr upper bounds. **The unconditional claim
  `|Bohr(Γ,t)| ≤ |G|/17` from `Γ.card ≥ 1`, `t ≤ 1/25` is false**
  (`bohr_card_div17_counterexample275`: `Γ = {0}`, `t = 1/25` in
  `ZMod 2` gives `Bohr = G`; also `Γ = {χ}`, `χ ≠ 0` on `ZMod 3`,
  `t = 1/1600`, `Bohr = {0}`, `1 > 3/17`, regular).  True replacements:
  `card_bohrSet_le_half275` (one nontrivial `γ ∈ Γ`, `t ≤ 1/2`:
  disjoint-translate by an `a` with `Re γa < 0`, generalising
  MidpointCount `card_bohrSet_singleton_half_le_half142`), and
  `bohr_card_le_div275` (`|Bohr(Γ,t)| ≤ |G|/17` under the explicit
  spacing hypothesis `∀ m ≠ 0, |m| ≤ 16 → 2t < ‖γ(m•a)-1‖`, via
  17 pairwise disjoint translates indexed by `Fin 17`).
* §2 Density exponents `aB, aC`. From the in-tree lower bound
  `pow_card_mul_le_card_bohrSet` (BohrSets:244, the only absolute size
  lemma there): for `0 < t ≤ 2`,
  `a(t) := #Γ · logb₂(10/t)` satisfies `2^{-a(t)} ≤ |Bohr(Γ,t)|/|G|`
  (`exists_density_exponent_bohr276`), with a nat-ceil version.
  `aC` is then discharged with **no extra input**: `aC := aB` works
  because `|Bδ| ≤ |C|` (`density_exponent_C_of_card_le276`); and the
  `X`-density `2^{-(2dk'+1+aB)} ≤ |X|/|G|` is derived from the
  Cor. 4.13 ratio in `Stage2Pair269` (`X_density_of_stage2_276`).
  Remaining quantitative input: the bound
  `2dk'+1+2·aB ≤ 522·(d0+2)²` needs `logb₂(1/(ηρ)) = O((d0+2)²/#Γ)`,
  i.e. a `ρ` floor — absent from the field (see §4).
* §3 η-fit at `Dpar`: `2^{-Dpar} ≤ |Y|/|{-F}|` from
  `2dk'+1+aB ≤ Dpar` (`eta_fit_of_stage2_276`, the `η₂ = |Y|/|F|`
  computation; `eta_ge_of_stage2Pair269` is the different ratio
  `|X|/|Y|`), (Eta) from `|Bδ| ≤ |G|/17`
  (`eta_le_of_Bsmall276`), trigger `≤ 1/128` from `Stage2Pair269`
  clause 5 (`trigger_of_stage2Pair276`).
* §4 hlog. From the Sub330 floor
  `ρ·ν₀/(8·10⁶·#Γ²·(1+D263)) ≤ ρ'`, `ν₀ = √(2^{-Dpar})/512`:
  `logb₂(2πR/ρ') ≤ logb₂(2πR) + logb₂(Den) + logb₂(1/ρ) + (Dpar/2+9)`
  (`hlog_of_floor_explicit276`), and `≤ 268·(d0+2)²`
  (`hlog_le_of_floor276`) **modulo** `Dpar ≤ 525(d0+2)²` (from the
  `^4` budget, `Dpar_le_of_pow4_le276`) and the three explicit log
  hypotheses `logb₂(1/ρ), logb₂(2πR), logb₂(Den) ≤ (d0+2)²`.
  **Verdict: the verbatim `(d0+2)²` hlog is not derivable**: the
  `Dpar/2` term alone is `≤ 262.5·(d0+2)²` at the repaired budget
  (coefficient `> 1`), and `logb₂(1/ρ)` is unbounded from the field
  hypotheses.  The correct replacement that fits the record is
  `hlog ≤ 268·(d0+2)²` with constants enlarged by the same factor:
  `exponent_domination276`/`sbound_le_of_exponent_domination276`
  (`C10 ≥ 269·K63`, `Cd2 ≥ 269`) and `pof_clause276`.
* §5 Assembly `hDblEta270_discharge276_of_pair`: the repaired field
  (clause 1 replaced by `((Dpar:ℝ)+2)^4 ≤ 525^4·(d0+2)^8`) for a
  specific stage-2 pair with the stage-1 identification
  `Bδ = Bohr(Γ,ηρ)`, modulo exactly: `|Bδ| ≤ |G|/17` (supplied by
  `bohr_card_le_div275` under spacing), the exponent bound
  `2dk'+1+2·#Γ·logb₂(10/(ηρ)) ≤ 522·(d0+2)²`, and `hpof` in the
  `268·(d0+2)²` hlog form + Δ-rank.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub316B3
open Erdos787Analytic.Sub320M1a
open Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub323H77Weak
open Erdos787Analytic.Sub326DblEta
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub344EtaFit
open Erdos787Analytic.Sub350DblEta

namespace Erdos787Analytic.Sub355DblEta2

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Bohr upper bounds -/

/-- Some value of a nontrivial character has negative real part
(general-G form of MidpointCount `exists_re_neg142`: the character
sum is `0`, and `γ 0 = 1`). -/
theorem exists_re_neg276 {γ : AddChar G ℂ} (hγ : γ ≠ 0) :
    ∃ a : G, (γ a).re < 0 := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ x : G, γ x = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hγ
  have hre : ∑ x : G, (γ x).re = 0 := by
    have h := congrArg Complex.re hsum
    simpa [Complex.re_sum] using h
  have hall : ∀ x ∈ (Finset.univ : Finset G), (γ x).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hcon x)).mp hre
  have h0 := hall 0 (Finset.mem_univ 0)
  simp at h0

/-- `|Bohr(Γ,t)| ≤ |G|/2` from one `γ ∈ Γ` and one `a` with
`Re γa < 0`, for `t ≤ 1/2`: `Bohr` and its translate by `a` are
disjoint (general-G form of MidpointCount
`card_bohrSet_singleton_half_le_half142`). -/
theorem card_bohrSet_le_half_of_re_neg276 {Γ : Finset (AddChar G ℂ)}
    {t : ℝ} {γ : AddChar G ℂ} {a : G}
    (hγ : γ ∈ Γ) (ha : (γ a).re < 0) (ht : t ≤ 1 / 2) :
    ((bohrSet Γ t).card : ℝ) ≤ (Fintype.card G : ℝ) / 2 := by
  classical
  set C : Finset G := bohrSet Γ t with hCdef
  set Ca : Finset G := C.image (fun x => x + a) with hCadef
  have hcardCa : Ca.card = C.card :=
    Finset.card_image_of_injective C (fun u v huv => by
      have h := congrArg (· - a) huv
      simpa using h)
  have hdisj : Disjoint C Ca := by
    rw [Finset.disjoint_left]
    intro y hyC hyCa
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hyCa
    have hxdev : ‖γ x - 1‖ ≤ t := mem_bohrSet.mp hxC γ hγ
    have hydev : ‖γ (x + a) - 1‖ ≤ t := mem_bohrSet.mp hyC γ hγ
    have hnorm1 : ‖γ a - 1‖ ≤ 1 := by
      have heq : γ x * (γ a - 1) = (γ (x + a) - 1) - (γ x - 1) := by
        rw [AddChar.map_add_eq_mul]; ring
      have hle : ‖γ x * (γ a - 1)‖ ≤ 1 := by
        calc ‖γ x * (γ a - 1)‖ = ‖(γ (x + a) - 1) - (γ x - 1)‖ := by rw [heq]
          _ ≤ ‖γ (x + a) - 1‖ + ‖γ x - 1‖ := norm_sub_le _ _
          _ ≤ t + t := add_le_add hydev hxdev
          _ ≤ 1 := by linarith
      rwa [norm_mul, AddChar.norm_apply, one_mul] at hle
    have hre : |(γ a).re - 1| ≤ 1 := by
      have h := Complex.abs_re_le_norm (γ a - 1)
      have h2 : (γ a - 1).re = (γ a).re - 1 := by simp
      rw [h2] at h
      exact le_trans h hnorm1
    have h0le : (0 : ℝ) ≤ (γ a).re := by
      have h := (abs_le.mp hre).1
      linarith
    linarith
  have hcardle : (C ∪ Ca).card ≤ Fintype.card G :=
    Finset.card_le_univ _
  have hcardunion : (C ∪ Ca).card = 2 * C.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcardCa]; ring
  rw [hcardunion] at hcardle
  have hcast : (2 : ℝ) * (C.card : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast hcardle
  have hCcard : ((bohrSet Γ t).card : ℝ) = (C.card : ℝ) := rfl
  rw [hCcard]
  linarith

/-- `|Bohr(Γ,t)| ≤ |G|/2` from one nontrivial `γ ∈ Γ`, `t ≤ 1/2`.
Note: `Γ.card ≥ 1` alone does not suffice (the trivial character
may be the only member); the nontriviality hypothesis is essential. -/
theorem card_bohrSet_le_half276 {Γ : Finset (AddChar G ℂ)} {t : ℝ}
    (ht : t ≤ 1 / 2) (hex : ∃ γ ∈ Γ, γ ≠ 0) :
    ((bohrSet Γ t).card : ℝ) ≤ (Fintype.card G : ℝ) / 2 := by
  obtain ⟨γ, hγ, hγne⟩ := hex
  obtain ⟨a, ha⟩ := exists_re_neg276 hγne
  exact card_bohrSet_le_half_of_re_neg276 hγ ha ht

/-- **17 disjoint translates** `⇒ |Bohr(Γ,t)| ≤ |G|/17` (counting
`Finset.univ.biUnion` over `Fin 17`). -/
theorem card_bohr_le_div17_of_disjoint276 {Γ : Finset (AddChar G ℂ)}
    {t : ℝ} {a : Fin 17 → G}
    (hdisj : ∀ i j : Fin 17, i ≠ j →
      Disjoint ((bohrSet Γ t).image (fun x => x + a i))
        ((bohrSet Γ t).image (fun x => x + a j))) :
    ((bohrSet Γ t).card : ℝ) ≤ (Fintype.card G : ℝ) / 17 := by
  classical
  set B : Finset G := bohrSet Γ t with hBdef
  set U : Finset G := Finset.univ.biUnion (fun i => B.image (fun x => x + a i))
    with hUdef
  have hpair : ((Finset.univ : Finset (Fin 17)) : Set (Fin 17)).PairwiseDisjoint
      (fun i => B.image (fun x => x + a i)) := by
    intro i _ j _ hij
    exact hdisj i j hij
  have hcardU : U.card = ∑ i : Fin 17, (B.image (fun x => x + a i)).card :=
    Finset.card_biUnion hpair
  have himg : ∀ i : Fin 17, (B.image (fun x => x + a i)).card = B.card :=
    fun i => Finset.card_image_of_injective B (fun u v huv => by
      have h := congrArg (· - a i) huv
      simpa using h)
  simp only [himg] at hcardU
  have hsum : (∑ _i : Fin 17, B.card) = 17 * B.card := by
    rw [Finset.sum_const, Finset.card_univ]
    simp [Fintype.card_fin]
  have hle : U.card ≤ Fintype.card G :=
    Finset.card_le_univ _
  rw [hcardU, hsum] at hle
  have hcast : (17 : ℝ) * (B.card : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast hle
  have hBcard : ((bohrSet Γ t).card : ℝ) = (B.card : ℝ) := rfl
  rw [hBcard]
  linarith

/-- **`bohr_card_le_div275` (conditional form)**: `|Bohr(Γ,t)| ≤ |G|/17`
from `γ ∈ Γ` and a spacing element `a`: every nontrivial multiple
`m•a` with `|m| ≤ 16` satisfies `2t < ‖γ(m•a) - 1‖`.  Then the 17
translates by `j•a` (`j : Fin 17`) are pairwise disjoint.  The
hypotheses `Γ.card ≥ 1`, `t ≤ 1/25` alone do **not** imply the
conclusion (see `bohr_card_div17_counterexample276`); spacing is
the exact extra input. -/
theorem bohr_card_le_div275 {Γ : Finset (AddChar G ℂ)} {t : ℝ}
    {γ : AddChar G ℂ} {a : G} (hγ : γ ∈ Γ)
    (hspacing : ∀ m : ℤ, m ≠ 0 → |m| ≤ 16 → 2 * t < ‖γ (m • a) - 1‖) :
    ((bohrSet Γ t).card : ℝ) ≤ (Fintype.card G : ℝ) / 17 := by
  classical
  refine card_bohr_le_div17_of_disjoint276
    (a := fun i : Fin 17 => ((i.val : ℤ) • a)) ?_
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨b1, hb1, hb1eq⟩ := Finset.mem_image.mp hx
  obtain ⟨b2, hb2, hb2eq⟩ := Finset.mem_image.mp hx'
  have hγ1 : ‖γ b1 - 1‖ ≤ t := mem_bohrSet.mp hb1 γ hγ
  have hγ2 : ‖γ b2 - 1‖ ≤ t := mem_bohrSet.mp hb2 γ hγ
  set m : ℤ := (j.val : ℤ) - (i.val : ℤ) with hmdef
  have hmne : m ≠ 0 := by
    rw [hmdef]
    intro h
    apply hij
    have h2 : (j.val : ℤ) = (i.val : ℤ) := sub_eq_zero.mp h
    have h3 : j.val = i.val := by exact_mod_cast h2
    exact Fin.ext h3.symm
  have hmabs : |m| ≤ 16 := by
    have hi16 : i.val ≤ 16 := by have h := i.isLt; omega
    have hj16 : j.val ≤ 16 := by have h := j.isLt; omega
    have hi16Z : (i.val : ℤ) ≤ 16 := by exact_mod_cast hi16
    have hj16Z : (j.val : ℤ) ≤ 16 := by exact_mod_cast hj16
    have hi0 : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _
    have hj0 : (0 : ℤ) ≤ (j.val : ℤ) := Int.natCast_nonneg _
    rw [hmdef, abs_le]
    constructor <;> linarith
  have hsub : b1 - b2 = m • a := by
    have heq : b1 + ((i.val : ℤ) • a) = b2 + ((j.val : ℤ) • a) := by
      rw [hb1eq, hb2eq]
    calc b1 - b2 = (b1 + ((i.val : ℤ) • a)) - (b2 + ((i.val : ℤ) • a)) := by
          abel
      _ = (b2 + ((j.val : ℤ) • a)) - (b2 + ((i.val : ℤ) • a)) := by rw [heq]
      _ = ((j.val : ℤ) • a) - ((i.val : ℤ) • a) := by
          rw [add_sub_add_left_eq_sub]
      _ = m • a := by
          rw [hmdef, sub_zsmul]
          exact sub_eq_add_neg _ _
  have hnormeq : ‖γ (m • a) - 1‖ = ‖γ b1 - γ b2‖ := by
    rw [← hsub]
    have hne : γ b2 ≠ 0 :=
      norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
    have heq : γ (b1 - b2) - 1 = (γ b1 - γ b2) / γ b2 := by
      rw [AddChar.map_sub_eq_div]
      field_simp
    rw [heq, norm_div, AddChar.norm_apply, div_one]
  have hle : ‖γ b1 - γ b2‖ ≤ 2 * t := by
    calc ‖γ b1 - γ b2‖ = ‖(γ b1 - 1) - (γ b2 - 1)‖ := by congr 1; ring
      _ ≤ ‖γ b1 - 1‖ + ‖γ b2 - 1‖ := norm_sub_le _ _
      _ ≤ t + t := add_le_add hγ1 hγ2
      _ = 2 * t := by ring
  have hle2 : ‖γ (m • a) - 1‖ ≤ 2 * t := by
    rw [hnormeq]; exact hle
  have hsp := hspacing m hmne hmabs
  linarith

/-- **Counterexample to the unconditional `/17` claim** from
`Γ.card ≥ 1`, `t ≤ 1/25`: `Γ = {0}` (trivial character), `t = 1/25`
in `ZMod 2` gives `Bohr(Γ,t) = G`, of card `2 > 2/17`.  (Even with
`γ ≠ 0`: `Γ = {χ}` on `ZMod 3`, `t = 1/1600` gives `Bohr = {0}`,
`1 > 3/17`, and `(Γ,1)` is regular — see report.) -/
theorem bohr_card_div17_counterexample276 :
    ∃ (Γ : Finset (AddChar (ZMod 2) ℂ)) (t : ℝ),
      1 ≤ Γ.card ∧ 0 ≤ t ∧ t ≤ 1 / 25 ∧
        ¬ (((bohrSet Γ t).card : ℝ)
          ≤ (Fintype.card (ZMod 2) : ℝ) / 17) := by
  classical
  refine ⟨{0}, 1 / 25, by simp, by norm_num, by norm_num, ?_⟩
  have hB : bohrSet ({0} : Finset (AddChar (ZMod 2) ℂ)) (1 / 25 : ℝ)
      = Finset.univ := by
    ext x
    rw [mem_bohrSet]
    simp only [Finset.mem_univ, iff_true]
    intro γ hγ
    have hγ0 : γ = 0 := Finset.mem_singleton.mp hγ
    have e : ‖γ x - 1‖ = 0 := by rw [hγ0]; simp
    rw [e]
    norm_num
  rw [hB, Finset.card_univ, ZMod.card]
  norm_num

/-! ## §2. Density exponents `aB`, `aC` from the Bohr lower bound -/

/-- **Bohr density exponent**: for `0 < t ≤ 2`,
`a := #Γ · logb₂(10/t) ≥ 0` satisfies `2^{-a} ≤ |Bohr(Γ,t)|/|G|`.
Proof: `2^{-a} = (t/10)^#Γ` and `pow_card_mul_le_card_bohrSet`
(BohrSets:244).  This is the `aB` (at `t = ηρ`) and, via
`|Bδ| ≤ |C|`, the `aC` input of Sub350 §2. -/
theorem exists_density_exponent_bohr276 {Γ : Finset (AddChar G ℂ)}
    {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) :
    ∃ a : ℝ, 0 ≤ a ∧ a = (Γ.card : ℝ) * Real.logb 2 (10 / t)
      ∧ (2 : ℝ) ^ (-a)
        ≤ ((bohrSet Γ t).card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  refine ⟨(Γ.card : ℝ) * Real.logb 2 (10 / t), ?_, rfl, ?_⟩
  · have h10t : (1 : ℝ) ≤ 10 / t := by
      rw [le_div_iff₀ ht0]
      linarith
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.logb_nonneg (by norm_num) h10t)
  · have h2L : (2 : ℝ) ^ (Real.logb 2 (10 / t)) = 10 / t :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have h2a : (2 : ℝ) ^ ((Γ.card : ℝ) * Real.logb 2 (10 / t))
        = (10 / t) ^ Γ.card := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h2L,
        Real.rpow_natCast]
    have heq : (2 : ℝ) ^ (-((Γ.card : ℝ) * Real.logb 2 (10 / t)))
        = (t / 10) ^ Γ.card := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), h2a, ← inv_pow,
        inv_div]
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hlower := pow_card_mul_le_card_bohrSet (Γ := Γ) (ρ := t) ht0.le ht2
    rw [heq]
    rw [le_div_iff₀ hGpos]
    exact hlower

/-- Nat-ceil version of the Bohr density exponent. -/
theorem exists_nat_density_exponent_bohr276 {Γ : Finset (AddChar G ℂ)}
    {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) :
    ∃ n : ℕ, (2 : ℝ) ^ (-(n : ℝ))
        ≤ ((bohrSet Γ t).card : ℝ) / (Fintype.card G : ℝ)
      ∧ (n : ℝ) ≤ (Γ.card : ℝ) * Real.logb 2 (10 / t) + 1 := by
  obtain ⟨a, ha0, _haeq, hdens⟩ :=
    exists_density_exponent_bohr276 (Γ := Γ) (t := t) ht0 ht2
  refine ⟨Nat.ceil a, ?_, ?_⟩
  · refine le_trans ?_ hdens
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have h := Nat.le_ceil a
      linarith)
  · have h := Nat.ceil_lt_add_one ha0
    linarith

/-- **`aC` from `aB`**: if `2^{-aB} ≤ |Bδ|/|G|` and `|Bδ| ≤ |C|`
(stage-1 comparison, `stage1_strong269`), the *same* exponent
works for `C`.  No Bohr identification of `C` is needed. -/
theorem density_exponent_C_of_card_le276 {Bδ C : Finset G} {aB : ℝ}
    (hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ))
    (hdensB : (2 : ℝ) ^ (-aB)
      ≤ (Bδ.card : ℝ) / (Fintype.card G : ℝ)) :
    (2 : ℝ) ^ (-aB) ≤ (C.card : ℝ) / (Fintype.card G : ℝ) := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  refine le_trans hdensB ?_
  exact (div_le_div_iff_of_pos_right hGpos).mpr hBC

/-- **X-density from the Cor. 4.13 ratio** (assignment (2)
arithmetic): `|X|/|C| ≥ ½·2^{-2dk'}` (Stage2Pair269 clause 7)
times `2^{-aC} ≤ |C|/|G|` with `aC := aB` gives
`2^{-(2dk'+1+aB)} ≤ |X|/|G|`. -/
theorem X_density_of_stage2_276 {A2 Bδ C X Y : Finset G}
    {ε0 d aB : ℝ} {k' : ℕ}
    (hpair : Stage2Pair269 A2 ε0 Bδ C X Y d k')
    (hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ))
    (hdensB : (2 : ℝ) ^ (-aB)
      ≤ (Bδ.card : ℝ) / (Fintype.card G : ℝ)) :
    (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1 + aB))
      ≤ (X.card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  obtain ⟨_hXC, _hYBδ, hX, _hY, _htrig, _hratioY, hratioX⟩ := hpair
  have hdensC := density_exponent_C_of_card_le276 hBC hdensB
  have hCne : C.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    exact ⟨x, _hXC hx⟩
  have hCpos : (0 : ℝ) < (C.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hCne
  have hprod : (((1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))))
        * (2 : ℝ) ^ (-aB))
      ≤ ((X.card : ℝ) / (C.card : ℝ))
        * ((C.card : ℝ) / (Fintype.card G : ℝ)) :=
    mul_le_mul hratioX hdensC
      (Real.rpow_nonneg (by norm_num) _)
      (by positivity)
  have hprod_eq : ((X.card : ℝ) / (C.card : ℝ))
        * ((C.card : ℝ) / (Fintype.card G : ℝ))
      = (X.card : ℝ) / (Fintype.card G : ℝ) := by
    field_simp
  rw [hprod_eq] at hprod
  have hrpoweq : (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1 + aB))
      = ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))))
        * (2 : ℝ) ^ (-aB) := by
    have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ ((-1 : ℝ)) := by
      rw [Real.rpow_neg_one]; norm_num
    rw [h12, ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num),
      ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
    congr 1
    ring
  rw [hrpoweq]
  exact hprod

/-- **Y-density from the Cor. 4.13 ratio** (clause 6):
`2^{-(2dk'+1+aB)} ≤ |Y|/|G|`. -/
theorem Y_density_of_stage2_276 {A2 Bδ C X Y : Finset G}
    {ε0 d aB : ℝ} {k' : ℕ}
    (hpair : Stage2Pair269 A2 ε0 Bδ C X Y d k')
    (hdensB : (2 : ℝ) ^ (-aB)
      ≤ (Bδ.card : ℝ) / (Fintype.card G : ℝ)) :
    (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1 + aB))
      ≤ (Y.card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  obtain ⟨_hXC, hYBδ, _hX, hY, _htrig, hratioY, _hratioX⟩ := hpair
  have hBpos : (0 : ℝ) < (Bδ.card : ℝ) := by
    obtain ⟨y, hy⟩ := hY
    exact_mod_cast Finset.card_pos.mpr ⟨y, hYBδ hy⟩
  have hprod : (((1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))))
        * (2 : ℝ) ^ (-aB))
      ≤ ((Y.card : ℝ) / (Bδ.card : ℝ))
        * ((Bδ.card : ℝ) / (Fintype.card G : ℝ)) :=
    mul_le_mul hratioY hdensB
      (Real.rpow_nonneg (by norm_num) _)
      (by positivity)
  have hprod_eq : ((Y.card : ℝ) / (Bδ.card : ℝ))
        * ((Bδ.card : ℝ) / (Fintype.card G : ℝ))
      = (Y.card : ℝ) / (Fintype.card G : ℝ) := by
    field_simp
  rw [hprod_eq] at hprod
  have hrpoweq : (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1 + aB))
      = ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))))
        * (2 : ℝ) ^ (-aB) := by
    have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ ((-1 : ℝ)) := by
      rw [Real.rpow_neg_one]; norm_num
    rw [h12, ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num),
      ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
    congr 1
    ring
  rw [hrpoweq]
  exact hprod

/-! ## §3. (Eta), η-fit, trigger -/

/-- **(Eta)** `|Y| ≤ |{-F}|` from `|Bδ| ≤ |G|/17`
(Sub350 `card_negSublevel_ge275`: `|G|/17 ≤ |{-F}|`). -/
theorem eta_le_of_Bsmall276 {A2 Bδ C X Y : Finset G}
    {ε0 d : ℝ} {k' : ℕ}
    (hA2 : A2.Nonempty)
    (hpair : Stage2Pair269 A2 ε0 Bδ C X Y d k')
    (hBsmall : (Bδ.card : ℝ) ≤ (Fintype.card G : ℝ) / 17) :
    (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
  obtain ⟨_hXC, hYBδ, _hX, _hY, _htrig, _hratioY, _hratioX⟩ := hpair
  have h1 : (Y.card : ℝ) ≤ (Bδ.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hYBδ
  exact le_trans h1 (le_trans hBsmall (card_negSublevel_ge275 hA2))

/-- **η-fit at `Dpar`** (assignment (3)): `2^{-Dpar} ≤ |Y|/|{-F}|`
whenever `2dk'+1+aB ≤ Dpar`.  Uses `|Y| ≥ 2^{-(2dk'+1+aB)}|G|`
(`Y_density_of_stage2_276`, i.e. the clause-6 ratio
`|Y|/|Bδ| ≥ ½·2^{-2dk'}` — *not* `eta_ge_of_stage2Pair269`, which
is the ratio `|X|/|Y|`) and `|F| ≤ |G|`. -/
theorem eta_fit_of_stage2_276 {A2 Bδ C X Y : Finset G}
    {ε0 d aB : ℝ} {k' : ℕ} {Dpar : ℕ}
    (hA2 : A2.Nonempty)
    (hpair : Stage2Pair269 A2 ε0 Bδ C X Y d k')
    (hdensB : (2 : ℝ) ^ (-aB)
      ≤ (Bδ.card : ℝ) / (Fintype.card G : ℝ))
    (hDpar : 2 * d * (k' : ℝ) + 1 + aB ≤ (Dpar : ℝ)) :
    (1 : ℝ) / (2 : ℝ) ^ Dpar
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
  classical
  have hYdens := Y_density_of_stage2_276 hpair hdensB
  have hFne : (negSublevel269 A2 (1 / 16)).Nonempty :=
    negSublevel269_nonempty hA2 (by norm_num)
  have hFpos : (0 : ℝ)
      < ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFne
  have e1 : (1 : ℝ) / (2 : ℝ) ^ Dpar
      = (2 : ℝ) ^ (-((Dpar : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      one_div]
  have h2 : (2 : ℝ) ^ (-((Dpar : ℕ) : ℝ))
      ≤ (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1 + aB)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3 : (Y.card : ℝ) / (Fintype.card G : ℝ)
      ≤ (Y.card : ℝ)
        / ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hFpos
    exact_mod_cast Finset.card_le_univ _
  rw [e1]
  exact le_trans (le_trans h2 hYdens) h3

/-- **Trigger** for Sub330 `m1a_closed271` consumption: clause 5
of `Stage2Pair269` at `ε0 = 1/4` is exactly
`⟨X⋆Y, subInd262 A2 (1/16)⟩ ≤ 1/128` (Sub316 `stage3_core268`
trigger inputs use this form). -/
theorem trigger_of_stage2Pair276 {A2 Bδ C X Y : Finset G}
    {d : ℝ} {k' : ℕ}
    (hpair : Stage2Pair269 A2 (1 / 4) Bδ C X Y d k') :
    innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 (1 / 16)) ≤ 1 / 128 := by
  obtain ⟨_hXC, _hYBδ, _hX, _hY, htrig, _hratioY, _hratioX⟩ := hpair
  have e1 : ((1 / 4 : ℝ) / 4) = 1 / 16 := by norm_num
  rw [e1] at htrig
  norm_num at htrig
  exact htrig

/-! ## §4. hlog from the ρ′ floor -/

/-- `logb₂(√(2^{-Dpar})/512) = -(Dpar/2) - 9`. -/
theorem logb2_sqrt_div512_276 (Dpar : ℕ) :
    Real.logb 2 (Real.sqrt (1 / (2 : ℝ) ^ Dpar) / 512)
      = -((Dpar : ℝ) / 2) - 9 := by
  have hu : (0 : ℝ) < 1 / (2 : ℝ) ^ Dpar := by positivity
  have h1 : Real.logb 2 (1 / (2 : ℝ) ^ Dpar) = -(Dpar : ℝ) := by
    have e : (1 / (2 : ℝ) ^ Dpar) = ((2 : ℝ) ^ Dpar)⁻¹ := by rw [one_div]
    rw [e, Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    simp
  have hsqrt : Real.logb 2 (Real.sqrt (1 / (2 : ℝ) ^ Dpar))
      = -(Dpar : ℝ) / 2 := by
    rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hu, h1]
    ring
  have h512 : Real.logb 2 (512 : ℝ) = 9 := by
    have e : (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
    rw [e, Real.logb_pow,
      Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    norm_num
  rw [Real.logb_div (Real.sqrt_pos.mpr hu).ne' (by norm_num), hsqrt, h512]
  ring

/-- **hlog, explicit form**: from the uniform floor
`ρ·ν₀/Den ≤ ρ'` (`ν₀ = √(2^{-Dpar})/512`, Sub330
`rho'_floor_uniform271` shape with
`Den = 8·10⁶·#Γ²·(1+D263)`),
`logb₂(2πR/ρ') ≤ logb₂(2πR) + logb₂(Den) + logb₂(1/ρ) + (Dpar/2 + 9)`.
No hypothesis on `ρ` beyond positivity is used — the
`logb₂(1/ρ)` term is exactly the missing ρ-floor input. -/
theorem hlog_of_floor_explicit276 {ρ ρ' Den Rr : ℝ} {Dpar : ℕ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hDen : 0 < Den) (hRr : 0 < Rr)
    (hfloor : ρ * (Real.sqrt (1 / (2 : ℝ) ^ Dpar) / 512) / Den ≤ ρ') :
    Real.logb 2 (2 * Real.pi * Rr / ρ')
      ≤ Real.logb 2 (2 * Real.pi * Rr) + Real.logb 2 Den
        + Real.logb 2 (1 / ρ) + ((Dpar : ℝ) / 2 + 9) := by
  set ν0 : ℝ := Real.sqrt (1 / (2 : ℝ) ^ Dpar) / 512 with hνdef
  have hu : (0 : ℝ) < 1 / (2 : ℝ) ^ Dpar := by positivity
  have hνpos : 0 < ν0 := by
    rw [hνdef]
    exact div_pos (Real.sqrt_pos.mpr hu) (by norm_num)
  have hfloorpos : 0 < ρ * ν0 / Den := by positivity
  have hle : 2 * Real.pi * Rr / ρ' ≤ 2 * Real.pi * Rr * Den / (ρ * ν0) := by
    have h1 : 2 * Real.pi * Rr / ρ' ≤ 2 * Real.pi * Rr / (ρ * ν0 / Den) :=
      div_le_div_of_nonneg_left (by positivity) hfloorpos hfloor
    have e : 2 * Real.pi * Rr / (ρ * ν0 / Den)
        = 2 * Real.pi * Rr * Den / (ρ * ν0) := by
      rw [div_div_eq_mul_div]
    rwa [e] at h1
  have hargpos : (0 : ℝ) < 2 * Real.pi * Rr / ρ' := by
    exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hRr) hρ'
  have hlogle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    hargpos hle
  have hνlog : Real.logb 2 ν0 = -((Dpar : ℝ) / 2) - 9 := by
    rw [hνdef]
    exact logb2_sqrt_div512_276 Dpar
  have hsplit : Real.logb 2 (2 * Real.pi * Rr * Den / (ρ * ν0))
      = Real.logb 2 (2 * Real.pi * Rr) + Real.logb 2 Den
        + Real.logb 2 (1 / ρ) + ((Dpar : ℝ) / 2 + 9) := by
    have h2piR : (2 * Real.pi * Rr) ≠ 0 := by positivity
    rw [Real.logb_div (mul_ne_zero h2piR hDen.ne')
      (mul_ne_zero hρ.ne' hνpos.ne'),
      Real.logb_mul h2piR hDen.ne',
      Real.logb_mul hρ.ne' hνpos.ne', hνlog, one_div, Real.logb_inv]
    ring
  rw [hsplit] at hlogle
  exact hlogle

/-- `Dpar ≤ 525·(d0+2)²` from the `^4` budget
`((Dpar:ℝ)+2)^4 ≤ 525^4·(d0+2)^8` (Sub344/Sub350 repair). -/
theorem Dpar_le_of_pow4_le276 {Dpar : ℕ} {d0 : ℝ} (hd0 : 0 ≤ d0)
    (h : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8) :
    (Dpar : ℝ) ≤ 525 * (d0 + 2) ^ 2 := by
  by_contra hgt
  push_neg at hgt
  have hX2nn : (0 : ℝ) ≤ 525 * (d0 + 2) ^ 2 := by positivity
  have hlt : 525 * (d0 + 2) ^ 2 < (Dpar : ℝ) + 2 := by linarith
  have hpowlt : (525 * (d0 + 2) ^ 2) ^ 4 < ((Dpar : ℝ) + 2) ^ 4 :=
    pow_lt_pow_left₀ hlt hX2nn (by norm_num)
  have heq : (525 * (d0 + 2) ^ 2) ^ 4 = (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 := by
    ring
  rw [heq] at hpowlt
  linarith

/-- **hlog corollary**: `logb₂(2πR/ρ') ≤ 268·(d0+2)²` from the
floor, **modulo** the three explicit log inputs
`logb₂(1/ρ) ≤ (d0+2)²` (ρ-floor invariant — *not* in the B3 field),
`logb₂(2πR) ≤ (d0+2)²` (needs `R`, hence `r'`, control),
`logb₂(Den) ≤ (d0+2)²` (`Den = 8·10⁶·#Γ²·(1+D263)`; needs `#Γ, D263`
control), and the `^4` budget for `Dpar`.  The coefficient is
`262.5 (Dpar/2) + 2.25 (9/X2) + 3 ≤ 268`; in particular the floor
chain alone cannot give coefficient `1` (the `(d0+2)²` form of
Sub350 `hlogΔ`), because `Dpar/2` can be `262.5·(d0+2)²`. -/
theorem hlog_le_of_floor276 {ρ ρ' Den Rr d0 : ℝ} {Dpar : ℕ}
    (hd0 : 0 ≤ d0)
    (hDparpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hρlog : Real.logb 2 (1 / ρ) ≤ (d0 + 2) ^ 2)
    (hRlog : Real.logb 2 (2 * Real.pi * Rr) ≤ (d0 + 2) ^ 2)
    (hDenlog : Real.logb 2 Den ≤ (d0 + 2) ^ 2)
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hDen : 0 < Den) (hRr : 0 < Rr)
    (hfloor : ρ * (Real.sqrt (1 / (2 : ℝ) ^ Dpar) / 512) / Den ≤ ρ') :
    Real.logb 2 (2 * Real.pi * Rr / ρ') ≤ 268 * (d0 + 2) ^ 2 := by
  have hexplicit := hlog_of_floor_explicit276 hρ hρ' hDen hRr hfloor
  have hDparle := Dpar_le_of_pow4_le276 hd0 hDparpow4
  have hX2ge4 : (4 : ℝ) ≤ (d0 + 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num)
      (show (2 : ℝ) ≤ d0 + 2 by linarith) 2
    norm_num at h1
    exact h1
  linarith [hexplicit, hDparle, hρlog, hRlog, hDenlog, hX2ge4]

/-- **Generalised exponent domination** (Sub323
`exponent_domination4π270` at `hlog ≤ C0·(d0+2)²`): with
`(C0+1)·K63 ≤ C10`, `C0+1 ≤ Cd2`, `0 ≤ Cr`,
`R ≤ (r'+1) + K63·(d0+2)^8`,
`R·logb₂(4πR/ρ') ≤ E(C10,Cd2,Cr)`. -/
theorem exponent_domination276 {C10 Cd2 Cr C0 d0 ρ' : ℝ}
    {K63 : ℕ} {r' R : ℕ}
    (hd0 : 0 ≤ d0) (hC0 : 0 ≤ C0)
    (hC10 : (C0 + 1) * (K63 : ℝ) ≤ C10) (hCd2 : C0 + 1 ≤ Cd2)
    (hCr : 0 ≤ Cr)
    (hR : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hρ' : 0 < ρ') (hRpos : 0 < R)
    (hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ')
      ≤ C0 * (d0 + 2) ^ 2) :
    (R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ')
      ≤ C10 * (d0 + 2) ^ 10 + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
  classical
  have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  have hX2nn : (0 : ℝ) ≤ (d0 + 2) ^ 2 := by positivity
  have hX2ge1 : (1 : ℝ) ≤ (d0 + 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num)
      (show (1 : ℝ) ≤ d0 + 2 by linarith) 2
    simpa using h
  have hseg : C0 * (d0 + 2) ^ 2 + 1 ≤ (C0 + 1) * (d0 + 2) ^ 2 := by
    linarith [hX2ge1]
  have hlog4 : Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ')
      ≤ C0 * (d0 + 2) ^ 2 + 1 := by
    rw [logb2_fourPi_eq270 hρ' hRpos]
    linarith [hlog]
  have hterm3 : (0 : ℝ)
      ≤ Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
    apply mul_nonneg (mul_nonneg hCr (by positivity))
    exact Real.logb_nonneg (by norm_num)
      (by have hnn := Nat.cast_nonneg (α := ℝ) r'; linarith)
  have hA1 : C0 * (d0 + 2) ^ 2 + 1 ≤ Cd2 * (d0 + 2) ^ 2 :=
    le_trans hseg (mul_le_mul_of_nonneg_right hCd2 hX2nn)
  have hA : ((r' : ℝ) + 1) * (C0 * (d0 + 2) ^ 2 + 1)
      ≤ Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1) := by
    calc ((r' : ℝ) + 1) * (C0 * (d0 + 2) ^ 2 + 1)
        ≤ ((r' : ℝ) + 1) * (Cd2 * (d0 + 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hA1 (by positivity)
      _ = Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1) := by ring
  have hpow10 : (d0 + 2) ^ 8 * (d0 + 2) ^ 2 = (d0 + 2) ^ 10 := by
    rw [← pow_add]
  have hB : ((K63 : ℝ) * (d0 + 2) ^ 8) * (C0 * (d0 + 2) ^ 2 + 1)
      ≤ C10 * (d0 + 2) ^ 10 := by
    calc ((K63 : ℝ) * (d0 + 2) ^ 8) * (C0 * (d0 + 2) ^ 2 + 1)
        ≤ ((K63 : ℝ) * (d0 + 2) ^ 8) * ((C0 + 1) * (d0 + 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hseg (by positivity)
      _ = ((C0 + 1) * (K63 : ℝ)) * ((d0 + 2) ^ 8 * (d0 + 2) ^ 2) := by ring
      _ = ((C0 + 1) * (K63 : ℝ)) * (d0 + 2) ^ 10 := by rw [hpow10]
      _ ≤ C10 * (d0 + 2) ^ 10 :=
          mul_le_mul_of_nonneg_right hC10 (by positivity)
  calc (R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ')
      ≤ (R : ℝ) * (C0 * (d0 + 2) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hlog4 hRnn
    _ ≤ (((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
          * (C0 * (d0 + 2) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right hR (by
          have hnn : (0 : ℝ) ≤ C0 * (d0 + 2) ^ 2 :=
            mul_nonneg hC0 hX2nn
          linarith)
    _ = ((r' : ℝ) + 1) * (C0 * (d0 + 2) ^ 2 + 1)
        + ((K63 : ℝ) * (d0 + 2) ^ 8) * (C0 * (d0 + 2) ^ 2 + 1) := by ring
    _ ≤ Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1) + C10 * (d0 + 2) ^ 10 :=
        add_le_add hA hB
    _ ≤ C10 * (d0 + 2) ^ 10 + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
        linarith [hterm3]

/-- Record `sbound` from the 4π size at the generalised hlog
(Sub323 `sbound_le_of_exponent_domination4π270` form). -/
theorem sbound_le_of_exponent_domination276 {C10 Cd2 Cr C0 d0 ρ' N : ℝ}
    {K63 : ℕ} {r' R : ℕ}
    (hρ' : 0 < ρ') (hRpos : 0 < R) (hN : 0 ≤ N) (hd0 : 0 ≤ d0)
    (hC0 : 0 ≤ C0)
    (hC10 : (C0 + 1) * (K63 : ℝ) ≤ C10) (hCd2 : C0 + 1 ≤ Cd2)
    (hCr : 0 ≤ Cr)
    (hR : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ')
      ≤ C0 * (d0 + 2) ^ 2) :
    N * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
        + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
      ≤ (ρ' / (4 * Real.pi * (R : ℝ))) ^ R * N :=
  record_sbound_le4π270 hρ' hRpos hN
    (exponent_domination276 hd0 hC0 hC10 hCd2 hCr hR hρ' hRpos hlog)

/-- **Strong-Pof at the `268·(d0+2)²` hlog** (Sub350
`pof_clause275` with constants enlarged by the factor `269`):
for every `(Δ, ρ')` as in the field, a proper progression `P` of
rank `R = #(Γ∪Δ)+1` inside `Bohr(Γ∪Δ, ρ')` and inside a translate
(`θ' = 0`) of `Bohr(Γ,ρ)`, with record size bound.  [P from Sub323
`exists_properProg_product4π270`; size from
`sbound_le_of_exponent_domination276` at `C0 = 268`.] -/
theorem pof_clause276 {K63 : ℕ} {C10 Cd2 Cr d0 ρ : ℝ}
    {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)}
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (hρpos : 0 < ρ) (hρle1 : ρ ≤ 1)
    (hΓle : (Γ.card : ℝ) ≤ (r' : ℝ))
    (hd0 : 0 ≤ d0)
    (hC10 : ((268 : ℝ) + 1) * (K63 : ℝ) ≤ C10)
    (hCd2 : (268 : ℝ) + 1 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hlogΔ : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) / ρ')
        ≤ 268 * (d0 + 2) ^ 2)
    (hrankΔ : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ((Γ ∪ Δ).card : ℝ) + 1
        ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8) :
    ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
        (θ' : ∀ i, ZMod (Ns' i)),
        IsProperProg262 P r'' ∧ P.Nonempty
        ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ'
        ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ')
        ∧ (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
        ∧ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
            * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
              + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ (P.card : ℝ) := by
  classical
  intro Δ ρ' hρ'pos hρ'le _hreg'
  have hρ'le1 : ρ' ≤ 1 := le_trans hρ'le hρle1
  obtain ⟨P, R, hprog, hPsub, hReq, hsize⟩ :=
    exists_properProg_product4π270 (Γ' := Γ ∪ Δ) (ρ0 := ρ')
      hprime hinj hρ'pos.le hρ'le1
  have hRpos : 0 < R := by
    rw [hReq]
    omega
  have hRcast : (R : ℝ) = ((Γ ∪ Δ).card : ℝ) + 1 := by
    rw [hReq]
    push_cast
    ring
  have hrankP : (R : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 := by
    rw [hRcast]
    exact hrankΔ Δ ρ' hρ'pos hρ'le _hreg'
  have hRle : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8 := by
    linarith [hrankP, hΓle]
  have hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ')
      ≤ 268 * (d0 + 2) ^ 2 := by
    have h := hlogΔ Δ ρ' hρ'pos hρ'le _hreg'
    have e : (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) = (R : ℝ) := by
      rw [hReq]
    rwa [e] at h
  have hprodpos : (0 : ℝ) < ((∏ i, Ns' i : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (Ns' i)))
  have hPne : P.Nonempty := by
    have hpos : (0 : ℝ)
        < (ρ' / (4 * Real.pi * (R : ℝ))) ^ R
          * (2 * ((∏ i, Ns' i : ℕ) : ℝ)) :=
      mul_pos (pow_pos (div_pos hρ'pos (by positivity)) _)
        (mul_pos (by norm_num) hprodpos)
    have hPpos : (0 : ℝ) < (P.card : ℝ) := lt_of_lt_of_le hpos hsize
    exact Finset.card_pos.mp (by exact_mod_cast hPpos)
  have hPsubΓ : P ⊆ bohrSet Γ ρ := by
    intro x hx
    have hxB' : x ∈ bohrSet (Γ ∪ Δ) ρ' := hPsub hx
    rw [mem_bohrSet] at hxB' ⊢
    intro γ hγ
    have h := hxB' γ (Finset.mem_union_left Δ hγ)
    linarith [h, hρ'le]
  have hGcard : Fintype.card (∀ i, ZMod (Ns' i)) = ∏ i, Ns' i := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    exact ZMod.card (Ns' i)
  have hsbound := sbound_le_of_exponent_domination276
    (C0 := (268 : ℝ))
    (N := ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) (R := R) (ρ' := ρ')
    hρ'pos hRpos (Nat.cast_nonneg _) hd0 (by norm_num) hC10 hCd2 hCr hRle hlog
  have hbase : (0 : ℝ) ≤ (ρ' / (4 * Real.pi * (R : ℝ))) ^ R :=
    pow_nonneg (div_nonneg hρ'pos.le (by positivity)) _
  have hGle : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
      ≤ 2 * ((∏ i, Ns' i : ℕ) : ℝ) := by
    have e : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
        = ((∏ i, Ns' i : ℕ) : ℝ) := by exact_mod_cast hGcard
    rw [e]
    linarith [hprodpos.le]
  have hsizebound : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
        * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
          + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
          + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
      ≤ (P.card : ℝ) :=
    le_trans (le_trans hsbound
      (mul_le_mul_of_nonneg_left hGle hbase)) hsize
  refine ⟨P, R, 0, hprog, hPne, hPsub, ?_, hrankP, hsizebound⟩
  intro x hx
  exact Finset.mem_image.mpr ⟨x, hPsubΓ hx, by simp⟩

/-! ## §5. Assembly for a specific stage-1-identified pair -/

/-- **`hDblEta270_discharge276_of_pair`** — the repaired field
(Sub350 §6 form: clause 1 replaced by
`((Dpar:ℝ)+2)^4 ≤ 525^4·(d0+2)^8`) for a *specific* stage-2 pair
carrying the stage-1 identification `Bδ = Bohr(Γ,ηρ)`, modulo
exactly:
* the quantitative exponent bound
  `2dk'+1+2·#Γ·logb₂(10/(ηρ)) ≤ 522·(d0+2)²` (needs a `ρ` floor:
  `logb₂(1/(ηρ)) = O((d0+2)²/#Γ)` is not in the field hyps);
* `|Bδ| ≤ |G|/17` (supplied by `bohr_card_le_div275` under the
  spacing hypothesis; false unconditionally);
* `hpof` in `268·(d0+2)²` hlog form (supplied at the call site by
  `hlog_le_of_floor276` modulo the three log inputs) + Δ-rank
  (supplied by `h85_package271` at consumption).
`aB = aC = #Γ·logb₂(10/(ηρ))`
(`exists_density_exponent_bohr276` + `|Bδ| ≤ |C|`), so
`Dpar276 = ⌈2dk'+1+2·#Γ·logb₂(10/(ηρ))⌉₊`.  The trigger
(`≤ 1/128`, Sub330 `m1a_closed271` input) is included as a
separate conjunct, from `Stage2Pair269` clause 5. -/
theorem hDblEta270_discharge276_of_pair {K63 : ℕ} {C10 Cd2 Cr : ℝ}
    (hC10 : ((268 : ℝ) + 1) * (K63 : ℝ) ≤ C10)
    (hCd2 : (268 : ℝ) + 1 ≤ Cd2) (hCr : 0 ≤ Cr) :
    ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty → 0 ≤ d0 →
      ∀ {d : ℝ} {k' : ℕ} {Bδ C X Y : Finset (∀ i, ZMod (Ns' i))}
        {η : ℝ},
        Stage2Pair269 A2 (1 / 4) Bδ C X Y d k' →
        (Bδ.card : ℝ) ≤ (C.card : ℝ) → 0 ≤ d →
        Bδ = bohrSet Γ (η * ρ) → 0 < η * ρ → η * ρ ≤ 2 →
        (Bδ.card : ℝ)
          ≤ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) / 17 →
        (2 * d * (k' : ℝ) + 1
          + 2 * ((Γ.card : ℝ) * Real.logb 2 (10 / (η * ρ)))
          ≤ 522 * (d0 + 2) ^ 2) →
        (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
          0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
          Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) / ρ')
            ≤ 268 * (d0 + 2) ^ 2
          ∧ ((Γ ∪ Δ).card : ℝ) + 1
            ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8) →
        ∃ (Dpar : ℕ) (K : ℝ),
          Dpar = Nat.ceil (2 * d * (k' : ℝ) + 1
            + (Γ.card : ℝ) * Real.logb 2 (10 / (η * ρ))
            + (Γ.card : ℝ) * Real.logb 2 (10 / (η * ρ)))
          ∧ ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8
          ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          innerExp259 (convR260 (densR259 X) (densR259 Y))
            (subInd262 A2 (1 / 16)) ≤ 1 / 128 ∧
          (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
              (θ' : ∀ i, ZMod (Ns' i)),
              IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
              P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
              (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                  (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
                    + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                    + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
                ≤ (P.card : ℝ)) := by
  classical
  intro r' Ns' _inst Γ ρ A2 d0 hprime hinj _hreg hρpos hρle1 _hΓ1 hΓle
    hA2 hd0 d k' Bδ C X Y η hpair hBC hd hBδeq htpos ht2 hBsmall hexp hpof
  obtain ⟨aB, haBnn, haBeq, hdensB0⟩ :=
    exists_density_exponent_bohr276 (Γ := Γ) (t := η * ρ) htpos ht2
  have hdensB : (2 : ℝ) ^ (-aB)
      ≤ (Bδ.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) := by
    rw [hBδeq]
    exact hdensB0
  have hdensC : (2 : ℝ) ^ (-aB)
      ≤ (C.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) :=
    density_exponent_C_of_card_le276 hBC hdensB
  obtain ⟨Dpar, K, hDdef, hK1, hKle, hdbl, hEta, hηfit⟩ :=
    dbl_eta_first6_275 (B := bohrSet Γ ρ) hA2 hd haBnn haBnn hpair
      hdensB hdensC hBsmall
  have hexp0 : (0 : ℝ) ≤ 2 * d * (k' : ℝ) + 1 + aB + aB := by
    have h1 : (0 : ℝ) ≤ 2 * d * (k' : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hd) (Nat.cast_nonneg _)
    linarith
  have hexp' : 2 * d * (k' : ℝ) + 1 + aB + aB ≤ 522 * (d0 + 2) ^ 2 := by
    rw [haBeq]
    linarith [hexp]
  have hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 := by
    rw [hDdef]
    exact Dpar275_pow4_le hd0 hexp0 hexp'
  have hDdef' : Dpar = Nat.ceil (2 * d * (k' : ℝ) + 1
        + (Γ.card : ℝ) * Real.logb 2 (10 / (η * ρ))
        + (Γ.card : ℝ) * Real.logb 2 (10 / (η * ρ))) := by
    rw [hDdef, haBeq]
  have htrig := trigger_of_stage2Pair276 hpair
  refine ⟨Dpar, K, hDdef', hpow4, hK1, hKle, hdbl, hEta, hηfit, htrig, ?_⟩
  exact pof_clause276 hprime hinj hρpos hρle1 hΓle hd0 hC10 hCd2 hCr
    (fun Δ ρ' h1 h2 h3 => (hpof Δ ρ' h1 h2 h3).1)
    (fun Δ ρ' h1 h2 h3 => (hpof Δ ρ' h1 h2 h3).2)

end Erdos787Analytic.Sub355DblEta2

-- Upstream evidence checks (verbatim shapes consumed above).
#check @Erdos787Analytic.Sub350DblEta.hDblEta270_discharge275_repaired
#check @Erdos787Analytic.Sub350DblEta.dbl_eta_first6_275
#check @Erdos787Analytic.Sub330M1aResid.rho'_floor_uniform271
#check @Erdos787Analytic.Sub330M1aResid.exists_params271
#check @Erdos787Analytic.Sub316B3.stage3_core268
#check @Erdos787Analytic.Sub323H77Weak.record_sbound_le4π270
#check @Erdos787Analytic.pow_card_mul_le_card_bohrSet

#print axioms Erdos787Analytic.Sub355DblEta2.exists_re_neg276
#print axioms Erdos787Analytic.Sub355DblEta2.card_bohrSet_le_half276
#print axioms Erdos787Analytic.Sub355DblEta2.bohr_card_le_div275
#print axioms Erdos787Analytic.Sub355DblEta2.bohr_card_div17_counterexample276
#print axioms Erdos787Analytic.Sub355DblEta2.exists_density_exponent_bohr276
#print axioms Erdos787Analytic.Sub355DblEta2.density_exponent_C_of_card_le276
#print axioms Erdos787Analytic.Sub355DblEta2.X_density_of_stage2_276
#print axioms Erdos787Analytic.Sub355DblEta2.eta_fit_of_stage2_276
#print axioms Erdos787Analytic.Sub355DblEta2.eta_le_of_Bsmall276
#print axioms Erdos787Analytic.Sub355DblEta2.hlog_of_floor_explicit276
#print axioms Erdos787Analytic.Sub355DblEta2.hlog_le_of_floor276
#print axioms Erdos787Analytic.Sub355DblEta2.exponent_domination276
#print axioms Erdos787Analytic.Sub355DblEta2.pof_clause276
#print axioms Erdos787Analytic.Sub355DblEta2.hDblEta270_discharge276_of_pair
