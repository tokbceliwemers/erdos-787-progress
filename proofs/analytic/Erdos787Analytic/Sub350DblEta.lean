import Erdos787Analytic.Sub344EtaFit
import Erdos787Analytic.Sub326DblEta
import Erdos787Analytic.Sub330M1aResid
import Erdos787Analytic.Sub323H77Weak

/-!
# Sub275: discharge of the `hDblEta270` field (Sub342Capstone2:412-438)

Scratch only: `C:\Temp\opencode\sub275_dbleta.lean` (+ report
`C:\Temp\opencode\sub275_dbleta.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub275_dbleta.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub350DblEta`.

## The verbatim field (`Sub342Capstone2.hDblEta270`, lines 412-438)

For prime injective `Ns'`, regular `Γ ρ` with `0 < ρ ≤ 1`, `1 ≤ #Γ ≤ r'`,
`A2` nonempty with `2^{-(d0+1)} ≤ |A2|/|G|`, `0 ≤ d0`, and every stage-2
pair `(X, Y)` (`Stage2Shape269 A2 (1/4) X Y`), there exist `Dpar K` with

1. `(Dpar : ℝ) ≤ d0`                                    [verbatim clause]
2. `1 ≤ K ≤ 2^Dpar` and (Dbl) `|X + Bohr(Γ,ρ)| ≤ K|X|`
3. (Eta) `|Y| ≤ |negSublevel269 A2 (1/16)|`
4. (η-fit) `1/2^Dpar ≤ |Y| / |negSublevel269 A2 (1/16)|`
5. (strong-Pof) for every `Δ ρ'` (`0 < ρ' ≤ ρ`, regular `Γ∪Δ`),
   a proper progression `P` of rank `r'' ≤ #Γ + K63·(d0+2)^8` inside
   `Bohr(Γ∪Δ, ρ')` and a translate of `Bohr(Γ,ρ)`, with the record
   size bound `|G|·2^{-(C10(d0+2)^10 + Cd2(d0+2)^2(r'+1)
   + Cr(r'+1)logb₂(r'+1))} ≤ |P|`.

Consumption in `Sub342Capstone2.step270` (line 1963) feeds this field output
to `hB3stage3_272`, whose `hM1a` argument is Sub330 `m1a_closed271`
(`h85_package271` at `(X, Y, -F)`, `ε85 = 1/512`): that route needs
`(Dpar:ℝ) ≤ d0` (via `rank_allowance271`) and the *trigger*
`⟨X⋆Y, subInd262 A2 (1/16)⟩ ≤ 1/128`.  Note the trigger is **not** a
conjunct of `hDblEta270`: it is clause 5 of `Stage2Pair269` at
`ε0 = 1/4` (`(ε0/4)/8 = 1/128`), already carried by `Stage2Shape269`.

## What is proved here (see report for per-conjunct status)

* §1 `card_negSublevel_ge275`: unconditional Markov lower bound
  `|G|/17 ≤ |{-F}|` for `F = negSublevel269 A2 (1/16)`, from
  `𝔼 starDens259 A2 = 1` (`expectReal_starDens259`, Sub270Km44).
* §2 `dbl_eta_first6_275`: from a `Stage2Pair269` plus explicit real
  density exponents `aB, aC ≥ 0` with `2^{-aB} ≤ |Bδ|/|G|`,
  `2^{-aC} ≤ |C|/|G|` and the smallness input `|Bδ| ≤ |G|/17`, the
  explicit nat
  `Dpar275 := ⌈2·d·k' + 1 + aB + aC⌉₊`
  with `K ≤ 2^Dpar275` satisfies (Dbl) (via Sub326 `Dbl269` density
  route at `X`), (Eta), and the η-fit at `Dpar275`.  No `Dpar ≤ d0`
  is claimed here.
* §3 `Dpar275_pow4_le`: if the exponent is `≤ 522·(d0+2)^2` then
  `(Dpar275+2)^4 ≤ 525^4·(d0+2)^8` (the `M = 525^4` input of
  Sub344 `budget_fit274`), and `budget_fit275_of_eta` records the
  resulting `Dexp/D263` budget at `η = |Y|/|F|`.
* §4 `pof_clause275`: strong-Pof modulo exactly two explicit inputs
  for the produced `(Δ, ρ')`: the log bound
  `logb₂(2πR/ρ') ≤ (d0+2)^2` (`R = #(Γ∪Δ)+1`, Sub316 `hlog` clause;
  `hlog_of_rho'_le275` converts a `ρ'`-floor numeric bound into it)
  and the rank bound `#(Γ∪Δ)+1 ≤ #Γ + K63·(d0+2)^8`.  Progression and
  size are Sub323 `exists_properProg_product4π270` +
  `sbound_le_of_exponent_domination4π270` (constants `2K63 ≤ C10`,
  `2 ≤ Cd2`, `0 ≤ Cr`; cf. Sub316 `sbound_le_of_exponent_domination268`,
  `stage3_core268`).
* §5 `hDblEta270_discharge275`: the **verbatim field** (including
  clause 1 `(Dpar:ℝ) ≤ d0`), modulo exactly the inputs of §2/§4
  packaged as `hfit275` (density exponents + Bδ-smallness +
  `Dpar275 ≤ d0` fit) and `hpof275` (hlog + Δ-rank).  ⚠ The fit part
  of `hfit275` is precisely the inequality Sub344 refutes at the
  canonical assembly parameters (`counterexample_fit274`,
  `fit_refuted_tight274`): at those parameters the verbatim field is
  **not** dischargeable as stated.
* §6 `hDblEta270_discharge275_repaired`: the same field with clause 1
  replaced by `((Dpar:ℝ)+2)^4 ≤ 525^4·(d0+2)^8` (the Sub344 `^4`
  repair), modulo the exponent bound `2dk'+1+aB+aC ≤ 522(d0+2)^2`
  in place of `Dpar275 ≤ d0`.  Feeding this into `step270` requires
  replacing `rank_allowance271` (`Dpar ≤ d0`, `^6`) by Sub344
  `rank_allowance274` at the `h85_package271` call — not done here
  (scratch only, and `Sub342` is off-limits).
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
open Erdos787Analytic.Sub344EtaFit

namespace Erdos787Analytic.Sub350DblEta

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. The sublevel set is large: `|G|/17 ≤ |{-F}|` (unconditional) -/

/-- **Markov lower bound for `-F`** (`F = {starDens259 A2 ≤ 17/16}`):
`𝔼 starDens259 A2 = 1` (`expectReal_starDens259`) gives
`∑ starDens259 A2 = |G|`; on the complement of the sublevel set
`starDens259 A2 > 17/16`, so `(17/16)·|Fᶜ| ≤ |G|`, i.e.
`|Fᶜ| ≤ 16|G|/17` and `|F| ≥ |G|/17`.  Transported to
`negSublevel269` by `card_negSublevel269` (Sub320). -/
theorem card_negSublevel_ge275 {A2 : Finset G} (hA2 : A2.Nonempty) :
    (Fintype.card G : ℝ) / 17
      ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
  classical
  set S : Finset G := sublevelFinset269 A2 (1 / 16) with hSdef
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259
  have hsum : (∑ x : G, starDens259 A2 x) = (Fintype.card G : ℝ) := by
    have hexp := expectReal_starDens259 hA2
    unfold expectReal259 at hexp
    have h2 := congrArg
      (fun t : ℝ => (Fintype.card G : ℝ) * t) hexp
    rw [mul_inv_cancel_left₀ hGpos.ne', mul_one] at h2
    exact h2
  have hcompl : (17 / 16 : ℝ) * (Sᶜ.card : ℝ)
      ≤ ∑ x : G, starDens259 A2 x := by
    calc (17 / 16 : ℝ) * (Sᶜ.card : ℝ)
        = ∑ _x ∈ Sᶜ, (17 / 16 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ Sᶜ, starDens259 A2 x := by
          apply Finset.sum_le_sum
          intro x hx
          have hxnot : x ∉ S := Finset.mem_compl.mp hx
          rw [hSdef, mem_sublevelFinset269] at hxnot
          push_neg at hxnot
          have e : (1 : ℝ) + 1 / 16 = 17 / 16 := by norm_num
          rw [e] at hxnot
          exact hxnot.le
      _ ≤ ∑ x : G, starDens259 A2 x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => starDens259_nonneg hA2 x)
  have hcardadd : (Sᶜ.card : ℝ) + (S.card : ℝ)
      = (Fintype.card G : ℝ) := by
    have h := S.card_compl_add_card
    exact_mod_cast h
  have hcardneg : ((negSublevel269 A2 (1 / 16)).card : ℝ)
      = (S.card : ℝ) := by
    rw [card_negSublevel269]
  rw [hcardneg]
  linarith [hcompl, hsum, hcardadd]

/-! ## §2. (Dbl) + (Eta) + η-fit at the explicit `Dpar275` -/

/-- **First six conjuncts at `Dpar275 := ⌈2dk'+1+aB+aC⌉₊`** (generic
group, explicit stage-2 pair).  Inputs beyond `Stage2Pair269`:
real density exponents `aB, aC ≥ 0` for `Bδ, C` in `G` — in the
assembly these come from `Bδ = Bohr(Γ, ηρ)` / `C` a bijective image
of `Bohr(Γ, ρ)` (`stage1_strong269`, Sub321) via the in-tree Bohr
lower bound `pow_card_mul_le_card_bohrSet` (`(ρ/10)^#Γ·|G| ≤ |Bohr|`,
BohrSets:244), which `Stage2Shape269` itself does not retain — and
the smallness `|Bδ| ≤ |G|/17` (there is no absolute Bohr upper bound
`≤ (Cρ)^d|G|` in-tree; only relative dilation bounds).  Then:

* η-fit: `|Y|/|F| ≥ |Y|/|G| = (|Y|/|Bδ|)·(|Bδ|/|G|)
  ≥ 2^{-(2dk'+1)}·2^{-aB} ≥ 2^{-Dpar275}` (using `|F| ≤ |G|`, §1 for
  `F` nonempty/positivity);
* (Dbl): `|X|/|G| ≥ 2^{-(2dk'+1+aC)}`, so Sub326 `Dbl269` (density
  route) at `A := X`, `d0 := 2dk'+aC` gives `K = 2^Dpar275` with
  `|X + B| ≤ K|X|` for the Bohr set `B`;
* (Eta): `|Y| ≤ |Bδ| ≤ |G|/17 ≤ |{-F}|` by §1.

No `(Dpar:ℝ) ≤ d0` clause is claimed (cf. Sub344 T5/T10: it is
refuted at canonical parameters); see §5/§6. -/
theorem dbl_eta_first6_275 {A2 Bδ C X Y B : Finset G} {ε0 d aB aC : ℝ}
    {k' : ℕ}
    (hA2 : A2.Nonempty) (hd : 0 ≤ d) (haB : 0 ≤ aB) (haC : 0 ≤ aC)
    (hpair : Stage2Pair269 A2 ε0 Bδ C X Y d k')
    (hdensB : (2 : ℝ) ^ (-aB)
      ≤ (Bδ.card : ℝ) / (Fintype.card G : ℝ))
    (hdensC : (2 : ℝ) ^ (-aC)
      ≤ (C.card : ℝ) / (Fintype.card G : ℝ))
    (hBsmall : (Bδ.card : ℝ) ≤ (Fintype.card G : ℝ) / 17) :
    ∃ (Dpar : ℕ) (K : ℝ),
      Dpar = Nat.ceil (2 * d * (k' : ℝ) + 1 + aB + aC)
      ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar
      ∧ ((sumset265 X B).card : ℝ) ≤ K * (X.card : ℝ)
      ∧ (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ)
      ∧ (1 : ℝ) / (2 : ℝ) ^ Dpar
        ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
  classical
  obtain ⟨hXC, hYBδ, hX, hY, _htrig, hratioY, hratioX⟩ := hpair
  set Dpar : ℕ := Nat.ceil (2 * d * (k' : ℝ) + 1 + aB + aC) with hDdef
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259
  have hBpos : (0 : ℝ) < (Bδ.card : ℝ) := by
    obtain ⟨y, hy⟩ := hY
    exact_mod_cast Finset.card_pos.mpr ⟨y, hYBδ hy⟩
  have hCne : C.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    exact ⟨x, hXC hx⟩
  have hCpos : (0 : ℝ) < (C.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hCne
  have hFne : (negSublevel269 A2 (1 / 16)).Nonempty :=
    negSublevel269_nonempty hA2 (by norm_num)
  have hFpos : (0 : ℝ)
      < ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFne
  have hceil : 2 * d * (k' : ℝ) + 1 + aB + aC ≤ (Dpar : ℝ) :=
    Nat.le_ceil _
  -- Product step: (ratio)·(density exponent) bounds `|Y|/|G|`, `|X|/|G|`.
  have hprod_eq : ∀ {S T : Finset G}, (0 : ℝ) < (T.card : ℝ) →
      ((S.card : ℝ) / (T.card : ℝ)) * ((T.card : ℝ) / (Fintype.card G : ℝ))
        = (S.card : ℝ) / (Fintype.card G : ℝ) := by
    intro S T hT
    field_simp
  have hrpoweq : ∀ {t a : ℝ},
      (2 : ℝ) ^ (-(t + 1 + a))
        = ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t)) * (2 : ℝ) ^ (-a) := by
    intro t a
    have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ ((-1 : ℝ)) := by
      rw [Real.rpow_neg_one]; norm_num
    rw [h12, ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num),
      ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
    congr 1
    ring
  have hYdens : (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1 + aB))
      ≤ (Y.card : ℝ) / (Fintype.card G : ℝ) := by
    have hprod : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))))
          * (2 : ℝ) ^ (-aB)
        ≤ ((Y.card : ℝ) / (Bδ.card : ℝ))
          * ((Bδ.card : ℝ) / (Fintype.card G : ℝ)) :=
      mul_le_mul hratioY hdensB
        (Real.rpow_nonneg (by norm_num) _)
        (by positivity)
    rw [hprod_eq hBpos] at hprod
    rw [hrpoweq]
    exact hprod
  have hXdens : (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1 + aC))
      ≤ (X.card : ℝ) / (Fintype.card G : ℝ) := by
    have hprod : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))))
          * (2 : ℝ) ^ (-aC)
        ≤ ((X.card : ℝ) / (C.card : ℝ))
          * ((C.card : ℝ) / (Fintype.card G : ℝ)) :=
      mul_le_mul hratioX hdensC
        (Real.rpow_nonneg (by norm_num) _)
        (by positivity)
    rw [hprod_eq hCpos] at hprod
    rw [hrpoweq]
    exact hprod
  -- (Eta)
  have hEta : (Y.card : ℝ)
      ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
    have h1 : (Y.card : ℝ) ≤ (Bδ.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hYBδ
    exact le_trans h1 (le_trans hBsmall (card_negSublevel_ge275 hA2))
  -- η-fit at `Dpar`
  have hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
    have e1 : (1 : ℝ) / (2 : ℝ) ^ Dpar
        = (2 : ℝ) ^ (-((Dpar : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
        one_div]
    have h2 : (2 : ℝ) ^ (-((Dpar : ℕ) : ℝ))
        ≤ (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1 + aB)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hceil, haC])
    have h3 : (Y.card : ℝ) / (Fintype.card G : ℝ)
        ≤ (Y.card : ℝ)
          / ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hFpos
      exact_mod_cast Finset.card_le_univ _
    rw [e1]
    exact le_trans (le_trans h2 hYdens) h3
  -- (Dbl) via Sub326 `Dbl269` density route at `A := X`
  have hd0nn : (0 : ℝ) ≤ 2 * d * (k' : ℝ) + aC := by
    have h1 : (0 : ℝ) ≤ 2 * d * (k' : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hd) (Nat.cast_nonneg _)
    linarith
  have hdensX' : (2 : ℝ) ^ (-((2 * d * (k' : ℝ) + aC) + 1))
      ≤ (X.card : ℝ) / (Fintype.card G : ℝ) := by
    have e : -((2 * d * (k' : ℝ) + aC) + 1)
        = -(2 * d * (k' : ℝ) + 1 + aC) := by ring
    rw [e]
    exact hXdens
  have hDpar : (2 * d * (k' : ℝ) + aC) + 1 ≤ (Dpar : ℝ) := by
    linarith [hceil, haB]
  obtain ⟨K, _hKpos, hK1, hKle, hdbl⟩ :=
    Dbl269 (A := X) (B := B) (d0 := 2 * d * (k' : ℝ) + aC)
      (Dpar := Dpar) hd0nn hX hdensX' hDpar
  exact ⟨Dpar, K, rfl, hK1, hKle, hdbl, hEta, hηfit⟩

/-! ## §3. `^4` budget for `Dpar275` (Sub344 repair) -/

/-- **`(Dpar275+2)^4 ≤ 525^4·(d0+2)^8`** from the exponent bound
`2dk'+1+aB+aC ≤ 522·(d0+2)^2` (the `M = 525^4` input of Sub344
`budget_fit274`/`rank_allowance274`; cf. Sub344 `Dpar_pow4_le274`,
where the chain `k_in ≤ 6(d0+2)`, `k2 ≤ 132(d0+2)`, `k3 ≤ 261(d0+2)`
gives `2dk3+1 ≤ 522(d0+2)^2`). -/
theorem Dpar275_pow4_le {d0 d aB aC : ℝ} {k' : ℕ}
    (hd0 : 0 ≤ d0)
    (hexp0 : 0 ≤ 2 * d * (k' : ℝ) + 1 + aB + aC)
    (hexp : 2 * d * (k' : ℝ) + 1 + aB + aC ≤ 522 * (d0 + 2) ^ 2) :
    ((Nat.ceil (2 * d * (k' : ℝ) + 1 + aB + aC) : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 := by
  set X2 : ℝ := (d0 + 2) ^ 2 with hXdef
  have hX2 : (4 : ℝ) ≤ X2 := by
    rw [hXdef]
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num)
      (show (2 : ℝ) ≤ d0 + 2 by linarith) 2
    norm_num at h
    exact h
  have hDp : ((Nat.ceil (2 * d * (k' : ℝ) + 1 + aB + aC) : ℕ) : ℝ)
      ≤ 524 * X2 := by
    have h := Nat.ceil_lt_add_one hexp0
    linarith [h, hexp, hX2]
  have hDp2 : ((Nat.ceil (2 * d * (k' : ℝ) + 1 + aB + aC) : ℕ) : ℝ) + 2
      ≤ 525 * X2 := by linarith [hDp, hX2]
  calc (((Nat.ceil (2 * d * (k' : ℝ) + 1 + aB + aC) : ℕ) : ℝ) + 2) ^ 4
      ≤ (525 * X2) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hDp2 4
    _ = (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 := by
        rw [hXdef]; ring

/-- **Budget at `(Y, -F)` from the η-fit** (Sub344 `budget_fit274`
interface): with `((Dpar:ℝ)+2)^4 ≤ M·(d0+2)^8` (e.g. `M = 525^4`
from `Dpar275_pow4_le`) and `8·M·Css271+16 ≤ K63`, the `Dexp` of
Sub317 at `ε = 1/512`, `kk = Dpar+10` satisfies the `D263` rank
allowance `4·D263+1 ≤ K63·(d0+2)^8` — with no `(Dpar:ℝ) ≤ d0`
hypothesis (contrast Sub330 `rank_allowance271`). -/
theorem budget_fit275_of_eta {Dpar : ℕ} {K η d0 M : ℝ} {K63n : ℕ}
    (hM : 0 ≤ M) (hK63ge : 8 * M * Css271 + 16 ≤ (K63n : ℝ))
    (hd0 : 0 ≤ d0)
    (hpow : ((Dpar : ℝ) + 2) ^ 4 ≤ M * (d0 + 2) ^ 8)
    (hηpos : 0 < η) (hη1 : η ≤ 1)
    (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η)
    (hK1 : 1 ≤ K) (hK : K ≤ (2 : ℝ) ^ Dpar) :
    ∃ Dexp D263 : ℝ,
      Dexp ≤ Css271 * ((Dpar : ℝ) + 2) ^ 4
      ∧ 2 * Dexp + 4 * Real.log 2 ≤ D263
      ∧ 4 * D263 + 1 ≤ (K63n : ℝ) * (d0 + 2) ^ 8
      ∧ (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η := by
  obtain ⟨Dexp, D263, _hDexpEq, hDexpLe, hAllow, hRank⟩ :=
    budget_fit274 hM hK63ge hd0 hpow hηpos hη1 hηfit hK1 hK
  exact ⟨Dexp, D263, hDexpLe, hAllow, hRank, hηfit⟩

/-! ## §4. Strong-Pof clause modulo `hlog` + Δ-rank -/

/-- **hlog from a `ρ'`-floor numeric bound**: if
`2πR ≤ ρ'·2^{(d0+2)^2}` then `logb₂(2πR/ρ') ≤ (d0+2)^2`
(Sub316 `hlog` clause of `exponent_domination268`).  At the
consumption site the floor is Sub330 `rho'_floor_uniform271`
(`ρ' ≥ ρ·(√(2^{-Dpar})/512)/(8·10⁶·#Γ²·(1+D263))`); turning it
into this numeric bound needs lower bounds on `ρ` and `ν` and
upper bounds on `Γ, R, D263` — the first is absent from the B3
field (Sub316 `rho'_ge_of_floor268` docstring), so `hnum` remains
an explicit input. -/
theorem hlog_of_rho'_le275 {ρ' : ℝ} {R : ℕ} {d0 : ℝ}
    (hρ'pos : 0 < ρ') (hRpos : 0 < R)
    (hnum : 2 * Real.pi * (R : ℝ)
      ≤ ρ' * (2 : ℝ) ^ ((d0 + 2) ^ 2)) :
    Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ') ≤ (d0 + 2) ^ 2 := by
  have hRposR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hRpos
  have hargpos : (0 : ℝ) < 2 * Real.pi * (R : ℝ) / ρ' :=
    div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hRposR) hρ'pos
  have hle : 2 * Real.pi * (R : ℝ) / ρ' ≤ (2 : ℝ) ^ ((d0 + 2) ^ 2) := by
    rw [div_le_iff₀ hρ'pos]
    exact le_trans hnum (le_of_eq (mul_comm _ _))
  exact (Real.logb_le_iff_le_rpow (by norm_num) hargpos).mpr hle

/-- **Strong-Pof (verbatim conjunct 5) modulo `hlogΔ` + `hrankΔ`**:
for every `(Δ, ρ')` as in the field, a proper progression `P` of
rank `R = #(Γ∪Δ)+1` inside `Bohr(Γ∪Δ, ρ')` and inside a translate
(`θ' = 0`) of `Bohr(Γ,ρ)`, with record size bound.  [P from Sub323
`exists_properProg_product4π270` (4π form, factor 2 retained);
size from Sub323 `sbound_le_of_exponent_domination4π270` =
`record_sbound_le4π270 ∘ exponent_domination4π270`, under
`2K63 ≤ C10`, `2 ≤ Cd2`, `0 ≤ Cr` (record fields `hC10ge/hCd2ge/hCr`
of `KmInputs272`).  `|G| = ∏ Ns'ᵢ` by `Fintype.card_pi`/`ZMod.card`.] -/
theorem pof_clause275 {K63 : ℕ} {C10 Cd2 Cr d0 ρ : ℝ}
    {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)}
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (hρpos : 0 < ρ) (hρle1 : ρ ≤ 1)
    (hΓle : (Γ.card : ℝ) ≤ (r' : ℝ))
    (hd0 : 0 ≤ d0)
    (hC10 : 2 * (K63 : ℝ) ≤ C10) (hCd2 : 2 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hlogΔ : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) / ρ')
        ≤ (d0 + 2) ^ 2)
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
      ≤ (d0 + 2) ^ 2 := by
    have h := hlogΔ Δ ρ' hρ'pos hρ'le _hreg'
    have e : (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) = (R : ℝ) := by
      rw [hReq]
    rwa [e] at h
  -- `P` nonempty from the positive 4π size lower bound.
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
  -- `P ⊆ Bohr(Γ,ρ)` (then translate by `θ' = 0`).
  have hPsubΓ : P ⊆ bohrSet Γ ρ := by
    intro x hx
    have hxB' : x ∈ bohrSet (Γ ∪ Δ) ρ' := hPsub hx
    rw [mem_bohrSet] at hxB' ⊢
    intro γ hγ
    have h := hxB' γ (Finset.mem_union_left Δ hγ)
    linarith [h, hρ'le]
  -- Record size: `|G|·2^{-E} ≤ (ρ'/(4πR))^R·|G| ≤ (ρ'/(4πR))^R·(2∏Ns') ≤ |P|`.
  have hGcard : Fintype.card (∀ i, ZMod (Ns' i)) = ∏ i, Ns' i := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    exact ZMod.card (Ns' i)
  have hsbound := sbound_le_of_exponent_domination4π270
    (N := ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) (R := R) (ρ' := ρ')
    hρ'pos hRpos (Nat.cast_nonneg _) hd0 hC10 hCd2 hCr hRle hlog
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

/-! ## §5. Verbatim-field discharge modulo the listed inputs -/

/-- **`hDblEta270_discharge275`** — the Sub342 `hDblEta270` field
verbatim, modulo exactly two explicit remaining inputs (in addition
to the record constants `2K63 ≤ C10`, `2 ≤ Cd2`, `0 ≤ Cr`):

* `hfit275`: for every stage-2 pair, `0 ≤ d` and density exponents
  `aB aC ≥ 0` with `2^{-aB} ≤ |Bδ|/|G|`, `2^{-aC} ≤ |C|/|G|`,
  `|Bδ| ≤ |G|/17`, and the fit `⌈2dk'+1+aB+aC⌉₊ ≤ d0`.
  ⚠ The fit clause is the `Dpar ≤ d0` requirement of the verbatim
  field; Sub344 (`counterexample_fit274`, `fit_refuted_tight274`)
  shows it fails at the canonical assembly parameters
  (`2dk'+1 = Θ(d0²)`), so this theorem is a *conditional* package,
  not an unconditional discharge — see §6 for the repaired form.
* `hpof275`: the `hlog` bound and the `Δ`-rank bound for every
  produced `(Δ, ρ')` (both fail for arbitrary `(Δ, ρ')`: large `Δ`
  breaks the rank clause, tiny `ρ'` breaks `hlog`/size; at the
  `step270` consumption site `(Δ, ρ')` comes from
  `h85_package271`, which supplies the rank bound and the
  `ρ'`-floor, leaving only the numeric `hlog`).

The trigger of Sub330 `m1a_closed271`/`dichotomy_closed271`
(`≤ 1/128` at `εs = 1/16`) is not a conjunct here: it is clause 5
of `Stage2Pair269` at `ε0 = 1/4`, carried by the shape hypothesis. -/
theorem hDblEta270_discharge275 {K63 : ℕ} {C10 Cd2 Cr : ℝ}
    (hC10 : 2 * (K63 : ℝ) ≤ C10) (hCd2 : 2 ≤ Cd2) (hCr : 0 ≤ Cr) :
    ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      0 ≤ d0 →
      (∀ {d : ℝ} {k' : ℕ} {Bδ C X Y : Finset (∀ i, ZMod (Ns' i))},
        Stage2Pair269 A2 (1 / 4) Bδ C X Y d k' →
        0 ≤ d ∧ ∃ aB aC : ℝ, 0 ≤ aB ∧ 0 ≤ aC
          ∧ (2 : ℝ) ^ (-aB)
            ≤ (Bδ.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
          ∧ (2 : ℝ) ^ (-aC)
            ≤ (C.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
          ∧ (Bδ.card : ℝ)
            ≤ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) / 17
          ∧ ((Nat.ceil (2 * d * (k' : ℝ) + 1 + aB + aC) : ℝ) ≤ d0)) →
      (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
        0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
        Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) / ρ')
          ≤ (d0 + 2) ^ 2
        ∧ ((Γ ∪ Δ).card : ℝ) + 1
          ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8) →
      ∀ {X Y : Finset (∀ i, ZMod (Ns' i))},
        Stage2Shape269 A2 (1 / 4) X Y →
        ∃ (Dpar : ℕ) (K : ℝ), (Dpar : ℝ) ≤ d0 ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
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
    hA2 _hdensA2 hd0 hfit hpof X Y hshape
  obtain ⟨d, k', Bδ, C, hpair, _hBC⟩ := hshape
  obtain ⟨hd, aB, aC, haB, haC, hdensB, hdensC, hBsmall, hDparle⟩ :=
    hfit hpair
  obtain ⟨Dpar, K, hDdef, hK1, hKle, hdbl, hEta, hηfit⟩ :=
    dbl_eta_first6_275 (B := bohrSet Γ ρ) hA2 hd haB haC hpair
      hdensB hdensC hBsmall
  have hDparle' : (Dpar : ℝ) ≤ d0 := by
    rw [hDdef]
    exact hDparle
  refine ⟨Dpar, K, hDparle', hK1, hKle, hdbl, hEta, hηfit, ?_⟩
  exact pof_clause275 hprime hinj hρpos hρle1 hΓle hd0 hC10 hCd2 hCr
    (fun Δ ρ' h1 h2 h3 => (hpof Δ ρ' h1 h2 h3).1)
    (fun Δ ρ' h1 h2 h3 => (hpof Δ ρ' h1 h2 h3).2)

/-! ## §6. Repaired form: `^4` budget in place of `Dpar ≤ d0` -/

/-- **`hDblEta270_discharge275_repaired`** — the verbatim field with
clause 1 `(Dpar:ℝ) ≤ d0` replaced by
`((Dpar:ℝ)+2)^4 ≤ 525^4·(d0+2)^8` (the Sub344 `^4` repair; feeds
`budget_fit274` at `M = 525^4`, §3).  Modulo the same inputs as §5,
with the fit clause replaced by the exponent bound
`2dk'+1+aB+aC ≤ 522·(d0+2)^2` (at canonical assembly parameters
this is the Sub344 T3 chain: `Dpar_pow4_le274`).  To use this form
at the `step270` consumption site, `h85_package271`'s
`rank_allowance271` step (which assumes `(Dpar:ℝ) ≤ d0` at `^6`)
must be replaced by Sub344 `rank_allowance274` — a downstream
patch outside this scratch scope. -/
theorem hDblEta270_discharge275_repaired {K63 : ℕ} {C10 Cd2 Cr : ℝ}
    (hC10 : 2 * (K63 : ℝ) ≤ C10) (hCd2 : 2 ≤ Cd2) (hCr : 0 ≤ Cr) :
    ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      0 ≤ d0 →
      (∀ {d : ℝ} {k' : ℕ} {Bδ C X Y : Finset (∀ i, ZMod (Ns' i))},
        Stage2Pair269 A2 (1 / 4) Bδ C X Y d k' →
        0 ≤ d ∧ ∃ aB aC : ℝ, 0 ≤ aB ∧ 0 ≤ aC
          ∧ (2 : ℝ) ^ (-aB)
            ≤ (Bδ.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
          ∧ (2 : ℝ) ^ (-aC)
            ≤ (C.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
          ∧ (Bδ.card : ℝ)
            ≤ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) / 17
          ∧ (2 * d * (k' : ℝ) + 1 + aB + aC ≤ 522 * (d0 + 2) ^ 2)) →
      (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
        0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
        Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) / ρ')
          ≤ (d0 + 2) ^ 2
        ∧ ((Γ ∪ Δ).card : ℝ) + 1
          ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8) →
      ∀ {X Y : Finset (∀ i, ZMod (Ns' i))},
        Stage2Shape269 A2 (1 / 4) X Y →
        ∃ (Dpar : ℕ) (K : ℝ),
          ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8
          ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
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
    hA2 _hdensA2 hd0 hfit hpof X Y hshape
  obtain ⟨d, k', Bδ, C, hpair, _hBC⟩ := hshape
  obtain ⟨hd, aB, aC, haB, haC, hdensB, hdensC, hBsmall, hexp⟩ :=
    hfit hpair
  obtain ⟨Dpar, K, hDdef, hK1, hKle, hdbl, hEta, hηfit⟩ :=
    dbl_eta_first6_275 (B := bohrSet Γ ρ) hA2 hd haB haC hpair
      hdensB hdensC hBsmall
  have hexp0 : (0 : ℝ) ≤ 2 * d * (k' : ℝ) + 1 + aB + aC := by
    have h1 : (0 : ℝ) ≤ 2 * d * (k' : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hd) (Nat.cast_nonneg _)
    linarith
  have hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 := by
    rw [hDdef]
    exact Dpar275_pow4_le hd0 hexp0 hexp
  refine ⟨Dpar, K, hpow4, hK1, hKle, hdbl, hEta, hηfit, ?_⟩
  exact pof_clause275 hprime hinj hρpos hρle1 hΓle hd0 hC10 hCd2 hCr
    (fun Δ ρ' h1 h2 h3 => (hpof Δ ρ' h1 h2 h3).1)
    (fun Δ ρ' h1 h2 h3 => (hpof Δ ρ' h1 h2 h3).2)

end Erdos787Analytic.Sub350DblEta

-- Upstream evidence checks (verbatim shapes consumed above).
#check @Erdos787Analytic.Sub342Capstone2.KmInputs272
#check @Erdos787Analytic.Sub326DblEta.Dbl269
#check @Erdos787Analytic.Sub344EtaFit.eta_fit_at_ceil274
#check @Erdos787Analytic.Sub344EtaFit.budget_fit274
#check @Erdos787Analytic.Sub344EtaFit.dexp_bound274
#check @Erdos787Analytic.Sub330M1aResid.dichotomy_closed271
#check @Erdos787Analytic.Sub330M1aResid.rho'_floor_uniform271
#check @Erdos787Analytic.Sub323H77Weak.exists_properProg_product4π270
#check @Erdos787Analytic.Sub323H77Weak.sbound_le_of_exponent_domination4π270
#check @Erdos787Analytic.Sub316B3.sbound_le_of_exponent_domination268
#check @Erdos787Analytic.Sub316B3.stage3_core268

#print axioms Erdos787Analytic.Sub350DblEta.card_negSublevel_ge275
#print axioms Erdos787Analytic.Sub350DblEta.dbl_eta_first6_275
#print axioms Erdos787Analytic.Sub350DblEta.Dpar275_pow4_le
#print axioms Erdos787Analytic.Sub350DblEta.budget_fit275_of_eta
#print axioms Erdos787Analytic.Sub350DblEta.hlog_of_rho'_le275
#print axioms Erdos787Analytic.Sub350DblEta.pof_clause275
#print axioms Erdos787Analytic.Sub350DblEta.hDblEta270_discharge275
#print axioms Erdos787Analytic.Sub350DblEta.hDblEta270_discharge275_repaired
