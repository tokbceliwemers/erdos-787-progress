import Erdos787Analytic.Sub321M45
import Erdos787Analytic.Sub291Km89Stage
import Erdos787Analytic.Sub284Km411
import Erdos787Analytic.Sub350DblEta

/-!
# Sub279: stage-2 witnesses preserved (repair of the Sub365 refutation)

Scratch only: `C:\Temp\opencode\sub279_stage2preserved.lean` (+ report
`C:\Temp\opencode\sub279_stage2preserved.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub279_stage2preserved.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub371Stage2Preserved`.

## Verbatim dropped identities (audit C:\Temp\Erdos787Handoff364.md §1)

* Sub321M45 `Stage2Shape269` (Sub321M45.lean:442-445) is
  `∃ (d : ℝ) (k' : ℕ) (Bδ C : Finset G), Stage2Pair269 A ε0 Bδ C X Y d k'
  ∧ (Bδ.card : ℝ) ≤ (C.card : ℝ)` — it retains only the pair ratios,
  subsets, nonemptiness and the `subInd` trigger. The proof of
  `stage1_strong269` (Sub321M45.lean:515-579) constructs
  `Bδ = bohrSet Γ (η * ρ)` and `C = (bohrSet Γ ρ).image (fun b => θ - b)`
  with `η = ε0 / (400 * r)`, `r = (Γ.card : ℝ)` (line 530,
  `set η := ε0 / (400 * r)`), and `θ ∈ bohrSet Γ ((1 + η) * ρ)`
  (line 547, from `stage1_package_of_smoothing263`), then returns them
  through an existential whose statement (lines 522-524) keeps only
  nonemptiness, the knorm bound and `(Bδ.card : ℝ) ≤ (C.card : ℝ)`.
* Sub312Bridges `stage2_ratio267` (Sub312Bridges.lean:857-913) chooses
  `d` from `exists_two_rpow_neg_eq263` (Sub291Km89Stage.lean:611-613:
  `d := Real.logb 2 ((Fintype.card G : ℝ) / (A.card : ℝ))`, giving
  `(A.card : ℝ) = (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ)`), chooses
  `n` from `exists_pow_lt_of_lt_one` at `a = (2:ℝ)^(-(ε/2))`,
  `ε = ε0/4` (Sub312:877-888: `set a := (2:ℝ)^(-(ε/2))`,
  `obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < ε/16 ...) ha1`),
  sets `k' := max k n` (Sub312:889), applies
  `cor413_local_witness262` (Sub284Km411.lean:845-862) and gets
  `hw2 : innerExp259 (convDens262 B' C') (sublevelInd262 A ε)
  ≤ 2 * (((2:ℝ)^(-(ε/2)))^k')` (Sub312:894-896, 911) — then returns
  (Sub312:863-871, 903) only `∃ d k' X Y` with `k ≤ k'`, subsets,
  nonemptiness, the converted `subInd` trigger and the two ratios.
  The `d`-logb equality, `k' = max k n`, the defining `n`-inequality
  `a^n < ε/16`, and the raw Cor. 4.13 bound `hw2` are all dropped.
  (Cor. 4.13 itself, Sub284:845-862, has no `n`: `k'` is a quantified
  input with `k ≤ k'`; `n` exists only in the Sub312 choice above.
  There is no closed-form `n := ⌈log ...⌉` in-tree.)

## Contents

* `Stage2Preserved279`: structure extending the `Stage2Shape269`
  conclusion (`toStage2Shape269`) with the explicit witnesses
  `Γ, ρ, η, θ, Bδ, C, d, k', k, n` and the preserved identities:
  `Bδ = bohrSet Γ (η*ρ)`, `C = (θ - ·) '' bohrSet Γ ρ`,
  `η = ε0/(400·#Γ)`, `θ ∈ bohrSet Γ ((1+η)*ρ)`,
  `d = logb₂(|G|/|A|)`, `k' = max k n` with
  `((2:ℝ)^(-(ε0/8)))^n < (ε0/4)/16`, the stage-1 knorm clause at `k`,
  and the raw Cor. 4.13 trigger `hcor413_trigger`.
* `actual_stage_outputs_preserved279`: the actual stage-1 outputs
  (Sub291 `stage1_package_of_smoothing263` at `η = ε0/(400·#Γ)`) fed
  into Sub284 `cor413_local_witness262` with the Sub312 choices of
  `d, n, k'` retained, satisfy `Stage2Preserved279`.
* Singleton (`X = Y = {0}`) analysis: the Sub365 shape tuple
  `d = 0, k' = 1` is excluded (`sub365_singleton_tuple_excluded279`:
  at `ε0 = 1/4`, `k' ≥ 257` and `d = logb₂(|G|/|A|) > 0` when
  `|A| < |G|`), and `C = {0}` forces `θ = 0` and
  `bohrSet Γ ρ = {0}` (`preserved_singleton_C_form`) — no
  contradiction by itself. The unconditional
  `¬Stage2Preserved279 A (1/4) {0} {0}` suggested in the assignment
  via an `A ⊆ C` clause is **not** proved, because `A ⊆ C` is not an
  actual-output property (Cor. 4.13 sifts `B' ⊆ Bδ`, `C' ⊆ C`; `A` is
  the host set) and the remaining identities are consistent with
  singletons `Bohr(Γ,ρ) = {0}`. What *is* excluded is the singleton
  together with the downstream budget cap
  (`singleton_budget_excluded279`, the Sub365 mechanism at the
  preserved `DparNat`).
* `eta_fit_preserved279`: at preserved witnesses (with
  `0 < ρ`, `0 < η`, `ηρ ≤ 2`),
  `2^{-DparNat} ≤ |Y| / |negSublevel269 A (1/16)|` for
  `DparNat = ⌈2·d·k' + #Γ·log₂(10/(ηρ)) + 1⌉₊`, from the Cor. 4.13
  ratio `|Y| ≥ ½·2^{-2dk'}|Bδ|`, the Bohr size bound
  `|Bδ| ≥ (ηρ/10)^{#Γ}|G|` (`pow_card_mul_le_card_bohrSet`,
  BohrSets.lean:244-247) and `|{-F}| ≤ |G|`.
  `DparNat_pow4_le_preserved279` gives the `525^4` budget from the
  explicit exponent bound `2dk'+1+#Γ·log₂(10/(ηρ)) ≤ 522(d0+2)^2`
  (Sub350 `Dpar275_pow4_le`, the Sub344 `budget_fit274` form);
  `budget_fit_preserved279` wraps Sub350 `budget_fit275_of_eta`.
  The log term is *not* bounded by the Sub344 T3 chain alone — the
  exponent bound is kept as an explicit hypothesis.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub284Km411
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub297OneStep
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub316B3
open Erdos787Analytic.Sub320M1a
open Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub344EtaFit
open Erdos787Analytic.Sub350DblEta
open scoped Function

namespace Erdos787Analytic.Sub371Stage2Preserved

/-! ## §1. The preserved structure -/

/-- **Stage-2 pair with the actual stage witnesses preserved**:
extends the `Stage2Shape269` conclusion (`toStage2Shape269` below)
by the explicit stage-1/stage-2 witnesses and their defining
identities (see the header for the verbatim dropped forms):

* `Bδ = bohrSet Γ (η * ρ)`, `C = (bohrSet Γ ρ).image (fun b => θ - b)`
  with `θ ∈ bohrSet Γ ((1 + η) * ρ)`;
* `η = ε0 / (400 * (Γ.card : ℝ))` (Sub291/Sub321 stage-1 shrink);
* `d = Real.logb 2 (|G| / |A|)` (hence `|A| = 2^{-d}·|G|`, the exact
  `hAcard` hypothesis of Cor. 4.13);
* `k' = max k n` where `n` satisfies the defining inequality of the
  Sub312 choice, `((2:ℝ)^(-((ε0/4)/2)))^n < (ε0/4)/16`
  (at `ε0 = 1/4`: `((2:ℝ)^(-(1/32)))^n < 1/256`, forcing `n ≥ 257`);
* `hpair : Stage2Pair269 A ε0 Bδ C X Y d k'` (subsets `X ⊆ C`,
  `Y ⊆ Bδ`, nonemptiness, the `subInd` trigger, both Cor. 4.13
  ratios) and `(Bδ.card : ℝ) ≤ (C.card : ℝ)`;
* `hstage1norm`: the stage-1 knorm output at the original `k`;
* `hcor413_trigger`: the raw Cor. 4.13 conclusion `hw2` at
  `ε = ε0/4` for the sifted pair `(B', C') = (Y, X)`. -/
structure Stage2Preserved279 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (ε0 : ℝ) (X Y : Finset G) where
  Γ : Finset (AddChar G ℂ)
  ρ : ℝ
  η : ℝ
  θ : G
  Bδ : Finset G
  C : Finset G
  d : ℝ
  k' : ℕ
  k : ℕ
  n : ℕ
  hρ : 0 ≤ ρ
  hΓ : 1 ≤ Γ.card
  hη_eq : η = ε0 / (400 * (Γ.card : ℝ))
  hBδ_eq : Bδ = bohrSet Γ (η * ρ)
  hC_eq : C = (bohrSet Γ ρ).image (fun b => θ - b)
  hθ_mem : θ ∈ bohrSet Γ ((1 + η) * ρ)
  hd_logb : d = Real.logb 2 ((Fintype.card G : ℝ) / (A.card : ℝ))
  hk'_eq : k' = max k n
  hn_lt : ((2 : ℝ) ^ (-((ε0 / 4) / 2))) ^ n < (ε0 / 4) / 16
  hk : 1 ≤ k
  hpair : Stage2Pair269 A ε0 Bδ C X Y d k'
  hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ)
  hstage1norm : 1 + 2 * (ε0 / 4) ≤ knormLoc261
    (convR260 (densR259 Bδ) (densR259 C)) (starDens259 A) k
  hcor413_trigger : innerExp259 (convDens262 Y X) (sublevelInd262 A (ε0 / 4))
    ≤ 2 * (((2 : ℝ) ^ (-((ε0 / 4) / 2))) ^ k')

/-- The preserved structure forgets to the shape-only conclusion. -/
theorem Stage2Preserved279.toStage2Shape269 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A X Y : Finset G} {ε0 : ℝ}
    (h : Stage2Preserved279 A ε0 X Y) :
    Stage2Shape269 A ε0 X Y :=
  ⟨h.d, h.k', h.Bδ, h.C, h.hpair, h.hBC⟩

/-- The density identity in Cor. 4.13's exact `hAcard` form. -/
theorem Stage2Preserved279.hdensity {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A X Y : Finset G} {ε0 : ℝ} (hA : A.Nonempty)
    (h : Stage2Preserved279 A ε0 X Y) :
    (A.card : ℝ) = (2 : ℝ) ^ (-h.d) * (Fintype.card G : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) / (A.card : ℝ) :=
    div_pos cardG_posR259 (cardA_posR259 hA)
  have h2 : (2 : ℝ) ^ (Real.logb 2 ((Fintype.card G : ℝ) / (A.card : ℝ)))
      = (Fintype.card G : ℝ) / (A.card : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hpos
  rw [h.hd_logb, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), h2]
  have hAne : (A.card : ℝ) ≠ 0 := cardA_ne259 hA
  have hGne : (Fintype.card G : ℝ) ≠ 0 := cardG_ne259 (G := G)
  field_simp

/-- The preserved-witness `Dpar` (nat form of
`2·d·k' + #Γ·log₂(10/(ηρ)) + 1`). -/
noncomputable def Stage2Preserved279.DparNat {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A X Y : Finset G} {ε0 : ℝ}
    (h : Stage2Preserved279 A ε0 X Y) : ℕ :=
  Nat.ceil (2 * h.d * (h.k' : ℝ)
    + (h.Γ.card : ℝ) * Real.logb 2 (10 / (h.η * h.ρ)) + 1)

/-! ## §2. Actual stage outputs satisfy the preserved structure -/

/-- **Actual stage outputs are preserved**: from the Sub291 stage-1
input (`IsRegularBohr Γ ρ`, `‖A⋆A‖_{k,B⋆B} ≥ 1+ε0`), Sub291
`stage1_package_of_smoothing263` at `η = ε0/(400·#Γ)` gives
`θ ∈ bohrSet Γ ((1+η)*ρ)` and the stage-1 knorm bound at the
*explicit* `Bδ = bohrSet Γ (η*ρ)`,
`C = (bohrSet Γ ρ).image (fun b => θ - b)` (Sub291:445-459,
591-592; Sub321:547-579 reproves the same); feeding that pair to
Sub284 `cor413_local_witness262` with the Sub312 choices
`d = logb₂(|G|/|A|)`, `n` from `exists_pow_lt_of_lt_one`,
`k' = max k n` (Sub312:873-896) gives sifted `B' ⊆ Bδ`, `C' ⊆ C`
(`X = C'`, `Y = B'`), with all defining identities retained in
`Stage2Preserved279`. This is exactly the construction inside
`stage1_of_isRegular263` + `stage2_ratio267`, but with the
identities that those statements drop kept as structure fields. -/
theorem actual_stage_outputs_preserved279 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty)
    {Γ : Finset (AddChar G ℂ)} {ρ ε0 : ℝ} {k : ℕ}
    (hρ : 0 ≤ ρ) (hΓ : 1 ≤ Γ.card) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hnorm : 1 + ε0 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A) k) :
    ∃ X Y : Finset G, ∃ h : Stage2Preserved279 A ε0 X Y,
      h.Γ = Γ ∧ h.ρ = ρ ∧ h.k = k := by
  classical
  -- Stage 1 at η = ε0/(400·#Γ) (Sub291:563-590, Sub321:526-553).
  set r : ℝ := (Γ.card : ℝ) with hrdef
  have hrpos : (0 : ℝ) < r := by
    rw [hrdef]
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hΓ)
  set η : ℝ := ε0 / (400 * r) with hηdef
  have hηpos : 0 < η := by
    rw [hηdef]
    exact div_pos hε0 (mul_pos (by norm_num) hrpos)
  have hηle : η ≤ 1 / (100 * r) := by
    have heq : (1 : ℝ) / (100 * r) = 4 / (400 * r) := by
      field_simp
      ring
    rw [hηdef, heq]
    have hpos400 : (0 : ℝ) < 400 * r := mul_pos (by norm_num) hrpos
    rw [div_le_div_iff_of_pos_right hpos400]
    linarith
  have hloss_eq : 100 * η * r = ε0 / 4 := by
    rw [hηdef]
    field_simp
    ring
  have hB0ne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  obtain ⟨θ, hθmem, hnormθ⟩ :=
    stage1_package_of_smoothing263 hA hρ hηpos.le hk hε0.le
      (by rw [hloss_eq]; linarith) (by rw [hloss_eq]; linarith)
      hnorm
      (fun f hf => cor710_of_isRegular262 hρ hηpos hηle hreg hf)
      (pow_gap263 hε0.le hε1 hk (by rw [hloss_eq]; linarith)
        (by rw [hloss_eq]))
  -- |Bδ| ≤ |C| at the explicit stage-1 pair (Sub321:554-579).
  have hr1 : (1 : ℝ) ≤ r := by
    rw [hrdef]
    exact_mod_cast hΓ
  have hηle1 : η ≤ 1 := by
    rw [hηdef, div_le_one (mul_pos (by norm_num) hrpos)]
    linarith [hε1, hr1]
  have hCcard : (((bohrSet Γ ρ).image (fun b => θ - b)).card : ℝ)
      = ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_image_of_injOn
      (s := bohrSet Γ ρ) (f := fun b => θ - b) (by
        intro a _ b _ hab
        have hab' : θ - a = θ - b := hab
        have h2 := congrArg (fun x : G => θ - x) hab'
        have e1 : θ - (θ - a) = a := by abel
        have e2 : θ - (θ - b) = b := by abel
        rw [e1, e2] at h2
        exact h2)
  have hBδle : ((bohrSet Γ (η * ρ)).card : ℝ)
      ≤ ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (bohrSet_mono (by
      calc η * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hηle1 hρ
        _ = ρ := one_mul _))
  have hBC : ((bohrSet Γ (η * ρ)).card : ℝ)
      ≤ (((bohrSet Γ ρ).image (fun b => θ - b)).card : ℝ) := by
    rw [hCcard]
    exact hBδle
  have hBδne : (bohrSet Γ (η * ρ)).Nonempty :=
    ⟨0, zero_mem_bohrSet (mul_nonneg hηpos.le hρ)⟩
  have hCne : ((bohrSet Γ ρ).image (fun b => θ - b)).Nonempty :=
    hB0ne.image _
  have hstage1norm : 1 + 2 * (ε0 / 4) ≤ knormLoc261
      (convR260 (densR259 (bohrSet Γ (η * ρ)))
        (densR259 ((bohrSet Γ ρ).image (fun b => θ - b))))
      (starDens259 A) k := by
    have e : (1 : ℝ) + 2 * (ε0 / 4) = 1 + ε0 / 2 := by ring
    rw [e]
    exact hnormθ
  -- Density exponent d = logb₂(|G|/|A|) (Sub291:611-622).
  set d : ℝ := Real.logb 2 ((Fintype.card G : ℝ) / (A.card : ℝ)) with hddef
  have hd : (A.card : ℝ) = (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ) := by
    have hpos : (0 : ℝ) < (Fintype.card G : ℝ) / (A.card : ℝ) :=
      div_pos cardG_posR259 (cardA_posR259 hA)
    have h2 : (2 : ℝ) ^ (Real.logb 2 ((Fintype.card G : ℝ) / (A.card : ℝ)))
        = (Fintype.card G : ℝ) / (A.card : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hpos
    rw [hddef, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), h2]
    have hAne : (A.card : ℝ) ≠ 0 := cardA_ne259 hA
    have hGne : (Fintype.card G : ℝ) ≠ 0 := cardG_ne259 (G := G)
    field_simp
  -- Stage-2 exponent choices (Sub312:874-893), retained.
  set ε : ℝ := ε0 / 4 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; linarith
  have hεle1 : ε ≤ 1 := by rw [hεdef]; linarith
  set a : ℝ := (2 : ℝ) ^ (-(ε / 2)) with hadef
  have ha0 : 0 ≤ a := by
    rw [hadef]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le
  have ha1 : a < 1 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (ε / 2) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    have heq : a = ((2 : ℝ) ^ (ε / 2))⁻¹ := by
      rw [hadef, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq]
    exact inv_lt_one_of_one_lt₀ hgt
  obtain ⟨n, hn⟩ :=
    exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 16 by linarith) ha1
  set k' : ℕ := max k n with hk'def
  have hk'ge : k ≤ k' := le_max_left _ _
  have hnge : n ≤ k' := le_max_right _ _
  have hapow : a ^ k' ≤ a ^ n := pow_le_pow_of_le_one ha0 ha1.le hnge
  have hbound : 2 * a ^ k' ≤ ε / 8 := by linarith [hn, hapow]
  -- Cor. 4.13 at (Bδ, C) (Sub312:894-896); hw2 retained verbatim.
  obtain ⟨B', C', hB'sub, hC'sub, _hw1, hw2, _hsizeprod, hsizeB, hsizeC⟩ :=
    cor413_local_witness262 hA hBδne hCne hk hk'ge hεpos.le hεle1 hd
      (by exact hstage1norm)
  have hsizepos : (0 : ℝ) < (1 / 2) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hB'ne : B'.Nonempty :=
    nonempty_of_ratio_pos263 hBδne (lt_of_lt_of_le hsizepos hsizeB)
  have hC'ne : C'.Nonempty :=
    nonempty_of_ratio_pos263 hCne (lt_of_lt_of_le hsizepos hsizeC)
  have htrig : innerExp259 (convR260 (densR259 C') (densR259 B'))
        (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8 := by
    calc innerExp259 (convR260 (densR259 C') (densR259 B'))
          (subInd262 A (ε0 / 4))
        = innerExp259 (convDens262 B' C') (sublevelInd262 A ε) := by
          rw [subInd_eq_sublevel263]
          congr 1
          funext x
          exact convR260_comm263 _ _ x
      _ ≤ 2 * (((2 : ℝ) ^ (-(ε / 2))) ^ k') := hw2
      _ ≤ ε / 8 := hbound
      _ = (ε0 / 4) / 8 := by rw [hεdef]
  refine ⟨C', B', {
    Γ := Γ
    ρ := ρ
    η := η
    θ := θ
    Bδ := bohrSet Γ (η * ρ)
    C := (bohrSet Γ ρ).image (fun b => θ - b)
    d := d
    k' := k'
    k := k
    n := n
    hρ := hρ
    hΓ := hΓ
    hη_eq := by rw [hηdef, hrdef]
    hBδ_eq := rfl
    hC_eq := rfl
    hθ_mem := hθmem
    hd_logb := hddef
    hk'_eq := hk'def
    hn_lt := by rw [← hεdef]; exact hn
    hk := hk
    hpair := ⟨hC'sub, hB'sub, hC'ne, hB'ne, htrig, hsizeB, hsizeC⟩
    hBC := hBC
    hstage1norm := hstage1norm
    hcor413_trigger := by rw [← hεdef]; exact hw2
  }, rfl, rfl, rfl⟩

/-! ## §3. η-fit at preserved witnesses, and the `525^4` budget -/

/-- **η-fit at preserved witnesses**: with `0 < ρ`, `0 < η`,
`ηρ ≤ 2` (the assembly range `0 < ρ ≤ 1`, `η ≤ 1`),
`2^{-DparNat} ≤ |Y| / |negSublevel269 A (1/16)|` where
`DparNat = ⌈2·d·k' + #Γ·log₂(10/(ηρ)) + 1⌉₊`. Proof: the Cor. 4.13
ratio from `hpair`, `|Y| ≥ ½·2^{-2dk'}|Bδ|`; the Bohr size bound
`|Bδ| ≥ (ηρ/10)^{#Γ}|G|` (`pow_card_mul_le_card_bohrSet` at radius
`ηρ`, using `hBδ_eq`) with `(ηρ/10)^{#Γ} = 2^{-#Γ·log₂(10/(ηρ))}`;
and `|{-F}| ≤ |G|`. The `|F|` denominator is
`negSublevel269 A (1/16)` as in the `DblEta` η-fit field
(Sub350:25). -/
theorem eta_fit_preserved279 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A X Y : Finset G} {ε0 : ℝ} (hA : A.Nonempty)
    (h : Stage2Preserved279 A ε0 X Y)
    (hρpos : 0 < h.ρ) (hηpos : 0 < h.η) (hηρ2 : h.η * h.ρ ≤ 2) :
    (1 : ℝ) / (2 : ℝ) ^ h.DparNat
      ≤ (Y.card : ℝ) / ((negSublevel269 A (1 / 16)).card : ℝ) := by
  classical
  obtain ⟨_hXC, hYBδ, _hX, hY, _htrig, hratioY, _hratioX⟩ := h.hpair
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259
  have htpos : (0 : ℝ) < h.η * h.ρ := mul_pos hηpos hρpos
  have hBpos : (0 : ℝ) < (h.Bδ.card : ℝ) := by
    obtain ⟨y, hy⟩ := hY
    exact_mod_cast Finset.card_pos.mpr ⟨y, hYBδ hy⟩
  have hsize : (((h.η * h.ρ) / 10) ^ h.Γ.card) * (Fintype.card G : ℝ)
      ≤ (h.Bδ.card : ℝ) := by
    rw [h.hBδ_eq]
    exact pow_card_mul_le_card_bohrSet htpos.le hηρ2
  have hpow_eq : (((h.η * h.ρ) / 10) ^ h.Γ.card)
      = (2 : ℝ) ^ (-((h.Γ.card : ℝ)
          * Real.logb 2 (10 / (h.η * h.ρ)))) := by
    set L : ℝ := Real.logb 2 (10 / (h.η * h.ρ)) with hLdef
    have h10t : (0 : ℝ) < 10 / (h.η * h.ρ) := div_pos (by norm_num) htpos
    have h2log : (2 : ℝ) ^ L = 10 / (h.η * h.ρ) := by
      rw [hLdef]
      exact Real.rpow_logb (by norm_num) (by norm_num) h10t
    have step1 : (2 : ℝ) ^ (-((h.Γ.card : ℝ) * L))
        = (((10 / (h.η * h.ρ)) : ℝ) ^ h.Γ.card)⁻¹ := by
      rw [← h2log, ← Real.rpow_natCast ((2 : ℝ) ^ L) h.Γ.card,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm L ((h.Γ.card : ℝ))]
    rw [step1, ← inv_pow, inv_div]
  have hdensB : (2 : ℝ) ^ (-((h.Γ.card : ℝ)
        * Real.logb 2 (10 / (h.η * h.ρ))))
      ≤ (h.Bδ.card : ℝ) / (Fintype.card G : ℝ) := by
    rw [← hpow_eq, le_div_iff₀ hGpos]
    exact hsize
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
  have hYdens : (2 : ℝ) ^ (-(2 * h.d * (h.k' : ℝ) + 1
        + (h.Γ.card : ℝ) * Real.logb 2 (10 / (h.η * h.ρ))))
      ≤ (Y.card : ℝ) / (Fintype.card G : ℝ) := by
    have hprod : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * h.d * (h.k' : ℝ))))
          * (2 : ℝ) ^ (-((h.Γ.card : ℝ)
              * Real.logb 2 (10 / (h.η * h.ρ))))
        ≤ ((Y.card : ℝ) / (h.Bδ.card : ℝ))
          * ((h.Bδ.card : ℝ) / (Fintype.card G : ℝ)) :=
      mul_le_mul hratioY hdensB
        (Real.rpow_nonneg (by norm_num) _)
        (by positivity)
    rw [hprod_eq hBpos] at hprod
    rw [hrpoweq]
    exact hprod
  have hFne : (negSublevel269 A (1 / 16)).Nonempty :=
    negSublevel269_nonempty hA (by norm_num)
  have hFpos : (0 : ℝ)
      < ((negSublevel269 A (1 / 16)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFne
  have h3 : (Y.card : ℝ) / (Fintype.card G : ℝ)
      ≤ (Y.card : ℝ) / ((negSublevel269 A (1 / 16)).card : ℝ) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hFpos
    exact_mod_cast Finset.card_le_univ _
  have hceil : 2 * h.d * (h.k' : ℝ)
        + (h.Γ.card : ℝ) * Real.logb 2 (10 / (h.η * h.ρ)) + 1
      ≤ (h.DparNat : ℝ) :=
    Nat.le_ceil _
  have e1 : (1 : ℝ) / (2 : ℝ) ^ h.DparNat
      = (2 : ℝ) ^ (-((h.DparNat : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      one_div]
  rw [e1]
  refine le_trans ?_ (le_trans hYdens h3)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [hceil]

/-- **`525^4` budget at the preserved `DparNat`**: from the explicit
exponent bound `2·d·k' + 1 + #Γ·log₂(10/(ηρ)) ≤ 522·(d0+2)^2`
(Sub350 `Dpar275_pow4_le` with `aC = 0`, the `M = 525^4` input of
Sub344 `budget_fit274`). The exponent bound itself is *not*
supplied by the Sub344 T3 chain (`k_in, k2, k3` bounds give only
`2dk3+1 ≤ 522(d0+2)^2`); it must additionally absorb the log term
`#Γ·log₂(10/(ηρ))` — hence it is an explicit hypothesis here. -/
theorem DparNat_pow4_le_preserved279 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A X Y : Finset G} {ε0 d0 : ℝ}
    (h : Stage2Preserved279 A ε0 X Y) (hd0 : 0 ≤ d0)
    (hexp0 : 0 ≤ 2 * h.d * (h.k' : ℝ) + 1
      + (h.Γ.card : ℝ) * Real.logb 2 (10 / (h.η * h.ρ)))
    (hexp : 2 * h.d * (h.k' : ℝ) + 1
      + (h.Γ.card : ℝ) * Real.logb 2 (10 / (h.η * h.ρ))
        ≤ 522 * (d0 + 2) ^ 2) :
    ((h.DparNat : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 := by
  have hDparEq : h.DparNat
      = Nat.ceil (2 * h.d * (h.k' : ℝ) + 1
        + (h.Γ.card : ℝ) * Real.logb 2 (10 / (h.η * h.ρ)) + 0) := by
    show Nat.ceil (2 * h.d * (h.k' : ℝ)
        + (h.Γ.card : ℝ) * Real.logb 2 (10 / (h.η * h.ρ)) + 1)
      = Nat.ceil (2 * h.d * (h.k' : ℝ) + 1
        + (h.Γ.card : ℝ) * Real.logb 2 (10 / (h.η * h.ρ)) + 0)
    congr 1
    ring
  rw [hDparEq]
  exact Dpar275_pow4_le hd0 (by linarith [hexp0]) (by linarith [hexp])

/-- **Budget fit at preserved witnesses** (Sub344 `budget_fit274`
form, via Sub350 `budget_fit275_of_eta`): η-fit at `DparNat` plus
the `525^4` exponent bound gives the `Dexp/D263` allowance with no
`Dpar ≤ d0` clause. Remaining explicit inputs: the exponent bound
`hexp` above, `|Y| ≤ |{-F}|` (as `(Y.card:ℝ) ≤ (|F|.card:ℝ)`), and
a doubling witness `1 ≤ K ≤ 2^{DparNat}`. -/
theorem budget_fit_preserved279 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A X Y : Finset G} {ε0 d0 K : ℝ} {K63n : ℕ}
    (hA : A.Nonempty) (h : Stage2Preserved279 A ε0 X Y)
    (hρpos : 0 < h.ρ) (hηpos : 0 < h.η) (hηρ2 : h.η * h.ρ ≤ 2)
    (hd0 : 0 ≤ d0)
    (hexp0 : 0 ≤ 2 * h.d * (h.k' : ℝ) + 1
      + (h.Γ.card : ℝ) * Real.logb 2 (10 / (h.η * h.ρ)))
    (hexp : 2 * h.d * (h.k' : ℝ) + 1
      + (h.Γ.card : ℝ) * Real.logb 2 (10 / (h.η * h.ρ))
        ≤ 522 * (d0 + 2) ^ 2)
    (hK63ge : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63n : ℝ))
    (hYF : (Y.card : ℝ)
      ≤ ((negSublevel269 A (1 / 16)).card : ℝ))
    (hK1 : 1 ≤ K) (hK : K ≤ (2 : ℝ) ^ h.DparNat) :
    ∃ Dexp D263 : ℝ,
      Dexp ≤ Css271 * ((h.DparNat : ℝ) + 2) ^ 4
      ∧ 2 * Dexp + 4 * Real.log 2 ≤ D263
      ∧ 4 * D263 + 1 ≤ (K63n : ℝ) * (d0 + 2) ^ 8
      ∧ (1 : ℝ) / (2 : ℝ) ^ h.DparNat
        ≤ (Y.card : ℝ) / ((negSublevel269 A (1 / 16)).card : ℝ) := by
  have hηfit := eta_fit_preserved279 hA h hρpos hηpos hηρ2
  have hpow := DparNat_pow4_le_preserved279 h hd0 hexp0 hexp
  have hFne : (negSublevel269 A (1 / 16)).Nonempty :=
    negSublevel269_nonempty hA (by norm_num)
  have hFpos : (0 : ℝ)
      < ((negSublevel269 A (1 / 16)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFne
  obtain ⟨_hXC, _hYBδ, _hX, hYne, _htrig2, _hrY2, _hrX2⟩ := h.hpair
  have hηpos' : (0 : ℝ)
      < (Y.card : ℝ) / ((negSublevel269 A (1 / 16)).card : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hYne) hFpos
  have hη1 : (Y.card : ℝ) / ((negSublevel269 A (1 / 16)).card : ℝ) ≤ 1 :=
    (div_le_one hFpos).mpr hYF
  exact budget_fit275_of_eta (M := (525 : ℝ) ^ 4) (by positivity)
    hK63ge hd0 hpow hηpos' hη1 hηfit hK1 hK

/-! ## §4. The singleton counterexample -/

/-- At `ε0 = 1/4` every preserved witness has `257 ≤ k'`: the
defining `n`-inequality is `((2:ℝ)^(-(1/32)))^n < 1/256`
(Sub344 `ge_257_of_pow_lt274`, T2), and `k' = max k n ≥ n`. -/
theorem preserved_k'_ge_257_of_quarter {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A X Y : Finset G}
    (h : Stage2Preserved279 A (1 / 4) X Y) :
    257 ≤ h.k' := by
  have hn1 : (((2 : ℝ) ^ (-(1 / 32 : ℝ))) ^ h.n) < 1 / 256 := by
    have h1 : (((1 / 4 : ℝ) / 4) / 2) = 1 / 32 := by norm_num
    have h2 : (((1 / 4 : ℝ) / 4) / 16) = 1 / 256 := by norm_num
    have hnn := h.hn_lt
    rw [h1, h2] at hnn
    exact hnn
  have hn257 : 257 ≤ h.n := ge_257_of_pow_lt274 hn1
  rw [h.hk'_eq]
  exact le_trans hn257 (le_max_right _ _)

/-- The preserved density exponent is positive when `A ≠ univ`:
`d = logb₂(|G|/|A|) > 0` iff `|A| < |G|`. -/
theorem preserved_d_pos_of_card_lt {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A X Y : Finset G} {ε0 : ℝ} (hA : A.Nonempty)
    (hlt : A.card < Fintype.card G) (h : Stage2Preserved279 A ε0 X Y) :
    0 < h.d := by
  rw [h.hd_logb]
  apply Real.logb_pos (by norm_num)
  rw [one_lt_div (by exact_mod_cast Finset.card_pos.mpr hA : (0 : ℝ) < A.card)]
  exact_mod_cast hlt

/-- **The Sub365 singleton shape tuple is not preserved**: the
witnesses `d = 0, k' = 1, Bδ = C = {0}` used in Sub365Audit
`singleton_shape` (Sub365Audit.lean:55) cannot occur for
`Stage2Preserved279` at `ε0 = 1/4` with `|A| < |G|`, since
`k' ≥ 257` (and `d > 0`). Note this excludes that *tuple*, not the
pair `X = Y = {0}` itself: the same pair with `d = logb₂(|G|/|A|)`,
`k' ≥ 257` still satisfies the ratio/trigger clauses. -/
theorem sub365_singleton_tuple_excluded279 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty)
    (hlt : A.card < Fintype.card G) :
    ¬ ∃ h : Stage2Preserved279 A (1 / 4) {0} {0},
      h.d = 0 ∧ h.k' = 1 ∧ h.Bδ = {0} ∧ h.C = {0} := by
  rintro ⟨h, _hd0, hk1, _, _⟩
  have h257 := preserved_k'_ge_257_of_quarter h
  omega

/-- `C = {0}` at preserved witnesses forces `θ = 0` and
`bohrSet Γ ρ = {0}` (since `0 ∈ Bohr(Γ,ρ)`). So the `C`-identity
and `Bδ`-identity reduce the singleton case to
`Bohr(Γ,ρ) = Bohr(Γ,ηρ) = {0}` — which is *not* a contradiction
(e.g. abstractly a rank-one `Γ = {χ}` with
`ρ < min_{x≠0} ‖χ(x)-1‖`); no `A ⊆ C` clause exists in the actual
outputs to contradict `|A| = ⌈p/2⌉`. -/
theorem preserved_singleton_C_form {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A X Y : Finset G} {ε0 : ℝ}
    (h : Stage2Preserved279 A ε0 X Y) (hC : h.C = {0}) :
    h.θ = 0 ∧ bohrSet h.Γ h.ρ = {0} := by
  have h0mem : (0 : G) ∈ bohrSet h.Γ h.ρ := zero_mem_bohrSet h.hρ
  have hθmemC : h.θ ∈ h.C := by
    rw [h.hC_eq]
    exact Finset.mem_image.mpr ⟨0, h0mem, by simp⟩
  have hθ0 : h.θ = 0 := by
    rw [hC] at hθmemC
    exact Finset.mem_singleton.mp hθmemC
  refine ⟨hθ0, ?_⟩
  ext b
  simp only [Finset.mem_singleton]
  constructor
  · intro hb
    have hmem : h.θ - b ∈ h.C := by
      rw [h.hC_eq]
      exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
    rw [hC, hθ0] at hmem
    have hneg : (0 : G) - b = 0 := Finset.mem_singleton.mp hmem
    rw [zero_sub] at hneg
    exact neg_eq_zero.mp hneg
  · intro hb
    rw [hb]
    exact h0mem

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- **Singleton + budget cap is excluded at large `|G|`** (the
Sub365 `not_dblEta` mechanism, now at the preserved `DparNat`):
if `2100 ≤ L` and `17·2^L < |G|`, no preserved singleton pair
satisfies both the η-fit at its own `DparNat` (proved
unconditionally in `eta_fit_preserved279`) and the `525^4` budget
cap at `d0 = 0` forcing `DparNat ≤ 2100`, against
`|{-F}| ≥ |G|/17` (Sub350 `card_negSublevel_ge275`). The η-fit
hypotheses `0 < ρ`, `0 < η`, `ηρ ≤ 2` are the assembly range,
kept explicit. -/
theorem singleton_budget_excluded279 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty)
    (h : Stage2Preserved279 A (1 / 4) {0} {0})
    (hρpos : 0 < h.ρ) (hηpos : 0 < h.η) (hηρ2 : h.η * h.ρ ≤ 2)
    {L : ℕ} (hL : 2100 ≤ L)
    (hlarge : (17 : ℝ) * (2 : ℝ) ^ L < (Fintype.card G : ℝ))
    (hbudget : ((h.DparNat : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (0 + 2) ^ 8) :
    False := by
  have hDle : h.DparNat ≤ 2100 := by
    by_contra! hgt
    have hg' : (2100 : ℝ) < (h.DparNat : ℝ) := by exact_mod_cast hgt
    have hlt := pow_lt_pow_left₀ (show (2100 : ℝ) < (h.DparNat : ℝ) + 2 by linarith)
      (by norm_num) (by decide : (4 : ℕ) ≠ 0)
    linarith [hbudget, hlt]
  have hneg := card_negSublevel_ge275 hA
  have hlarge2 : (2 : ℝ) ^ h.DparNat
      < ((negSublevel269 A (1 / 16)).card : ℝ) := by
    apply lt_of_le_of_lt
      (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (le_trans hDle hL))
    refine lt_of_lt_of_le ?_ hneg
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 17), mul_comm]
    exact hlarge
  have hηfit := eta_fit_preserved279 hA h hρpos hηpos hηρ2
  rw [Finset.card_singleton, Nat.cast_one] at hηfit
  exact (not_lt.mpr hηfit) (one_div_lt_one_div_of_lt (by positivity) hlarge2)

end Erdos787Analytic.Sub371Stage2Preserved

#print axioms Erdos787Analytic.Sub371Stage2Preserved.Stage2Preserved279.toStage2Shape269
#print axioms Erdos787Analytic.Sub371Stage2Preserved.Stage2Preserved279.hdensity
#print axioms Erdos787Analytic.Sub371Stage2Preserved.actual_stage_outputs_preserved279
#print axioms Erdos787Analytic.Sub371Stage2Preserved.eta_fit_preserved279
#print axioms Erdos787Analytic.Sub371Stage2Preserved.DparNat_pow4_le_preserved279
#print axioms Erdos787Analytic.Sub371Stage2Preserved.budget_fit_preserved279
#print axioms Erdos787Analytic.Sub371Stage2Preserved.preserved_k'_ge_257_of_quarter
#print axioms Erdos787Analytic.Sub371Stage2Preserved.preserved_d_pos_of_card_lt
#print axioms Erdos787Analytic.Sub371Stage2Preserved.sub365_singleton_tuple_excluded279
#print axioms Erdos787Analytic.Sub371Stage2Preserved.preserved_singleton_C_form
#print axioms Erdos787Analytic.Sub371Stage2Preserved.singleton_budget_excluded279
