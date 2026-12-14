import Erdos787Analytic.Sub395Capstone12
import Erdos787Analytic.Sub393Hfit283
import Erdos787Analytic.Sub389Hfit283
import Erdos787Analytic.Sub372RankCap
import Erdos787Analytic.Sub356HlogInv
import Erdos787Analytic.Sub344EtaFit

/-!
# Sub286: discharge of `hfit283` + `hpof283` fields (Sub395 `KmInputs282` site)

Scratch only: `C:\Temp\opencode\sub286_hfit283full.lean` (+ report
`C:\Temp\opencode\sub286_hfit283.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub286_hfit283full.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic`.
Namespace `Erdos787Analytic.Sub400Hfit283Full`.

Verbatim fields read (Sub395Capstone12 §6, lines 5568-5636):
* `DblEtaFit283` (`hfit283`, KmInputs280 field; consumed in
  `dblEtaRepaired278_of_280`): at a preserved witness `hh` with
  `hexp0/hexp` (`2·hh.d·hh.k'+1+#Γ·logb₂(10/(ηρ)) ≤ 522(d0+2)²`),
  `∃ Dpar K`, the `525^4` budget, `1≤K≤2^Dpar`, X-doubling against
  `bohrSet Γ ρ`, `|Y|≤|negSublevel269 A2 (1/16)|`, global η-fit.
  In `KmInputs282` (§7) this field is already discharged inline
  (`hfit283_discharge285`, modulo `|Bδ|≤|G|/17`); §1 below
  re-discharges the Sub395 copy modulo exactly the Eta clause.
* `DblEtaPof283` (`hpof283`): the same antecedents plus, for every
  `Dpar,K` satisfying the fit conjuncts, the ∀`Δ,ρ'` progression
  clause at `K63_278, C10_278=269·K63_278, Cd2_278=269, Cr_278=0`
  (exponent `C10·X^10+Cd2·X²·(r'+1)+…`, `X=d0+2`).

Verdicts (full audit in the report):
* `hfit283_discharge286` (§1, verbatim Sub395 field): proved modulo
  exactly `hEta_all` (`|Y|≤|−F|` at preserved witnesses), via
  Sub393 `hfit285_pointwise`. The field hypothesises `hexp`, so no
  exponent-bound discharge is needed on this route; the exponent
  bound is a *consumption obligation* at the `step277` site, where
  only the LOCAL form (§2) is available (global log term:
  Sub384 `global_hfit_not_from_dk283` countermodel, §0).
* `hfit283_local_discharge286` (§2, amended local field
  `DblEtaFit286Loc`): local exponent
  `2·d·hh.k'+1≤522X²`, the Sub372 `^4` budget at
  `DparLoc=⌈2d·hh.k'+1⌉₊+1`, the local η-fit
  `2^{-DparLoc}≤|X|/|L_loc|`, and the window bound — the window
  input `hW` of Sub372/Sub384 is *discharged* here (§2,
  `window_card_le286`, regularity dilate at `δ=2η`) rather than
  assumed. Remaining inputs exactly: `hFloc286`
  (`F∩(X+Y+B_η)` nonempty — not entailed by the trigger average),
  `htrans286` (`hh.k≤22·k_in`, the Sub295 transport fact, dropped
  by `Stage2Preserved279`), and the minimal-trigger choice
  `hh.n≤257` (forced `hh.n=257`; the stage-2 ratio does not
  transfer to `max hh.k 257`, `ratio_direction286`).
* `hpof283_discharge286` (§3, amended field `DblEtaPof286`): the
  verbatim `268·X²` ∀`Δ` form is not dischargeable (tiny regular
  `ρ'` violate it; the floor/rank inputs hold only at the h85
  produced pair). Amended form: produced-pair progression at
  enlarged constants (`Chlog285` coefficient, exponent `^10`),
  all `d0≥0`, via Sub393 `hpof285_at_m1a_produced`, composed with
  the sandwich discharge of `logb₂(1/ρ)`
  (`hpof286_at_instance_of_sandwich286`). §3 also gives the
  assignment's `X³` hlog form (`hlog286_discharge`, from Sub393's
  stronger `X²` coefficient form) and the Sub356 `^11` sbound
  consumption wrapper, with enlarged constants available at any
  prescribed bound (`exists_constants286`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub320M1a
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub356HlogInv
open Erdos787Analytic.Sub371Stage2Preserved
open Erdos787Analytic.Sub372RankCap
open Erdos787Analytic.Sub385Capstone10
open Erdos787Analytic.Sub393Hfit283

namespace Erdos787Analytic.Sub400Hfit283Full

/-! ## §0. Audit wrappers and `k_in` choice arithmetic -/

/-- The global exponent does not follow from the `d,k'` bounds
(Sub384 verbatim, via Sub389): the `#Γ·logb₂(10/(ηρ))` term is
uncontrolled by transport data. Hence the local route (§2) proves
the local exponent with no log term. -/
theorem global_hfit_not_from_dk286 :
    ∃ d0 d : ℝ, ∃ k' : ℕ, ∃ Γc t : ℝ,
      0 ≤ d0 ∧ 0 ≤ d ∧ d ≤ d0 + 1 ∧ (k' : ℝ) ≤ 132 * (d0 + 2)
      ∧ 0 < t ∧ t ≤ 2
      ∧ ¬ (2 * d * (k' : ℝ) + 1 + 2 * (Γc * Real.logb 2 (10 / t))
          ≤ 522 * (d0 + 2) ^ 2) :=
  Erdos787Analytic.Sub389Hfit283.global_hfit_not_from_dk284

/-- **Integer form of the `k_in` choice inequality**: for every
`m : ℕ`, `2^m ≤ (3/2)^(4m)`, since `(3/2)^4 = 81/16 ≥ 2`. (The
assignment's log form `4(d0+2)·log(3/2) ≥ (d+1)·log 2` is the
real-exponent equivalent; the nat form below is what the choice
`k_in = 4(⌈d0+1⌉₊+1)` needs.) -/
theorem pow_two_le_pow32_286 {m : ℕ} :
    (2 : ℝ) ^ m ≤ (3 / 2 : ℝ) ^ (4 * m) := by
  have h : (2 : ℝ) ^ m ≤ ((3 / 2 : ℝ) ^ 4) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) m
  rw [pow_mul]
  exact h

/-- **The forced choice `k_in = 4(⌈d0+1⌉₊+1)` satisfies the
Prop 8.9 choice inequality at integer exponent**: for
`d ≤ d0+1`, `2^{d+1} ≤ (3/2)^{k_in}` (rpow on the left). -/
theorem kin_choice_pow286 {d d0 : ℝ} (hd : d ≤ d0 + 1) :
    (2 : ℝ) ^ (d + 1)
      ≤ (3 / 2 : ℝ) ^ (4 * (Nat.ceil (d0 + 1) + 1)) := by
  have hceil : d0 + 1 ≤ ((Nat.ceil (d0 + 1) : ℕ) : ℝ) :=
    Nat.le_ceil _
  have hexp : d + 1 ≤ ((Nat.ceil (d0 + 1) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [hceil, hd]
  calc (2 : ℝ) ^ (d + 1)
      ≤ (2 : ℝ) ^ ((Nat.ceil (d0 + 1) + 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (2 : ℝ) ^ (Nat.ceil (d0 + 1) + 1) := by
        rw [Real.rpow_natCast]
    _ ≤ (3 / 2 : ℝ) ^ (4 * (Nat.ceil (d0 + 1) + 1)) :=
        pow_two_le_pow32_286

/-- `k_in ≤ 6(d0+2)` crude cast bound (Sub372/Sub384 chain;
`k_in ≤ 4(d0+2)` is false in general, e.g. `d0=0.1` gives
`k_in=12 > 8.4`). -/
theorem kin_cast_le286 {d0 : ℝ} (hd0 : 0 ≤ d0) :
    ((4 * (Nat.ceil (d0 + 1) + 1) : ℕ) : ℝ) ≤ 6 * (d0 + 2) := by
  have hX : (2 : ℝ) ≤ d0 + 2 := by linarith
  have hceilX : ((Nat.ceil (d0 + 1) : ℕ) : ℝ) ≤ d0 + 2 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ d0 + 1 by linarith)
    linarith [h]
  have hcast : ((4 * (Nat.ceil (d0 + 1) + 1) : ℕ) : ℝ)
      = 4 * (((Nat.ceil (d0 + 1) : ℕ) : ℝ) + 1) := by
    push_cast
    ring
  rw [hcast]
  linarith [hceilX, hX]

/-- **Local exponent arithmetic**: `2dk+1 ≤ 522(d0+2)²` from
`0≤d≤d0+1` and `k ≤ 132(d0+2)` (`264(d0+1)(d0+2)+1 ≤ 522(d0+2)²`
since `(d0+2)² ≥ 4`). -/
theorem exponent_local_le522_286 {d d0 kR : ℝ}
    (hd0 : 0 ≤ d0) (hdnn : 0 ≤ d) (hdle : d ≤ d0 + 1)
    (hkRnn : 0 ≤ kR) (hkR : kR ≤ 132 * (d0 + 2)) :
    2 * d * kR + 1 ≤ 522 * (d0 + 2) ^ 2 := by
  set X : ℝ := d0 + 2 with hXdef
  have hX : (2 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hX2 : (4 : ℝ) ≤ X ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hX 2
    norm_num at h
    exact h
  have h2d : 2 * d ≤ 2 * (d0 + 1) := by linarith [hdle]
  have hmul := mul_le_mul h2d hkR hkRnn
    (by linarith [hdnn] : (0 : ℝ) ≤ 2 * (d0 + 1))
  have hprod : (2 * (d0 + 1)) * (132 * X) ≤ 522 * X ^ 2 := by
    have hle : (d0 + 1) * X ≤ X ^ 2 := by
      have h1 : d0 + 1 ≤ X := by rw [hXdef]; linarith
      have h2 : (d0 + 1) * X ≤ X * X :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      have h3 : X * X = X ^ 2 := by ring
      linarith [h2, h3.le]
    nlinarith [hle, hX2]
  have heq : (d0 + 2) ^ 2 = X ^ 2 := by rw [hXdef]
  rw [heq]
  linarith [hmul, hprod, hX2]

/-- **`DparLoc ≤ 2dk_loc+3`** (ceil form): for `0 ≤ d`,
`⌈2dk+1⌉₊+1 ≤ 2dk+3` (real cast). -/
theorem DparLoc_le286 {d : ℝ} {k aB : ℕ} (hdnn : 0 ≤ d) :
    ((Nat.ceil (2 * d * (k : ℝ) + 1) + aB : ℕ) : ℝ)
      ≤ 2 * d * (k : ℝ) + 1 + 1 + (aB : ℝ) := by
  have hnn : (0 : ℝ) ≤ 2 * d * (k : ℝ) + 1 := by
    have h1 : (0 : ℝ) ≤ 2 * d * (k : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hdnn) (Nat.cast_nonneg _)
    linarith
  have h := Nat.ceil_lt_add_one hnn
  have hcast : ((Nat.ceil (2 * d * (k : ℝ) + 1) + aB : ℕ) : ℝ)
      = ((Nat.ceil (2 * d * (k : ℝ) + 1) : ℕ) : ℝ) + (aB : ℝ) := by
    push_cast
    ring
  rw [hcast]
  linarith [h]

/-! ## §1. `hfit283` verbatim (Sub395 field): modulo Eta exactly -/

/-- **`hfit283_discharge286`** — the Sub395 `DblEtaFit283` field
verbatim, modulo exactly the Eta input `hEta_all`
(`|Y| ≤ |−F|` at preserved witnesses; Sub393
`hfit283_discharge285` for the identical Sub385 body, here
re-targeted at the Sub395 copy via Sub393 `hfit285_pointwise`). -/
theorem hfit283_discharge286
    (hEta_all : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {X Y : Finset (∀ i, ZMod (Ns' i))}
      (hh : Stage2Preserved279 A2 (1 / 4) X Y),
      hh.Γ = Γ → hh.ρ = ρ →
      (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ)) :
    Erdos787Analytic.Sub395Capstone12.DblEtaFit283 := by
  intro r' Ns' instNs' Γ ρ A2 d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdens hd0 X Y hh hΓeq hρeq hηpos hηρ2 hexp0 hexp
  haveI : ∀ i, NeZero (Ns' i) := instNs'
  exact Erdos787Analytic.Sub393Hfit283.hfit285_pointwise
    hA2ne hdens hd0 hh hΓeq hρeq hηpos hηρ2
    hρpos hexp0 hexp (hEta_all hh hΓeq hρeq)

/-! ## §2. Local route: window discharged, amended field -/

/-- `max hh.k 257 ≤ hh.k'` (since `257 ≤ hh.n` always, Sub389
`preserved_n_ge_257284`): audit only — the stage-2 ratio does not
transfer to this smaller exponent (`ratio_direction286`), so the
local form below is stated at `hh.k'` under `hh.n ≤ 257`. -/
theorem kloc_le_kprime286 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A2 X Y : Finset G}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y) :
    max hh.k 257 ≤ hh.k' := by
  have hn257 : 257 ≤ hh.n :=
    (Erdos787Analytic.Sub389Hfit283.preserved_n_ge_257284 hh).1
  rw [hh.hk'_eq]
  exact max_le_max le_rfl hn257

/-- **Ratio direction audit**: the stage-2 ratio at `hh.k'`
(`½·2^{-2dk'} ≤ |X|/|C|`) does **not** transfer to the smaller
`k_loc = max hh.k 257` — the LHS *increases* as `k` decreases
(`d=1`, `k_loc=257`, `k'=10000` instance). Hence the local
η-fit exponent must be taken at `hh.k'`, and `hh.n ≤ 257`
(forced `hh.n = 257`, the minimal trigger choice of
Sub312 `stage2_ratio267` at `n := 257`) is essential at the
preserved-witness level (Sub384 `hfit279_discharge283`). -/
theorem ratio_direction286 :
    ¬ ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(514 : ℝ))
      ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(20000 : ℝ))) := by
  have hlt : (2 : ℝ) ^ (-(20000 : ℝ)) < (2 : ℝ) ^ (-(514 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hmul := mul_lt_mul_of_pos_left hlt
    (show (0 : ℝ) < 1 / 2 by norm_num)
  intro h
  linarith [h, hmul]

/-- Window inclusion at a preserved witness:
`X+Y+B_η ⊆ θ + B_{(1+2η)ρ}` (as an image finset), using
`X ⊆ C = (θ - ·)B_ρ`, `Y ⊆ B_δ = B_{ηρ}`, `B_η = B_{ηρ}`. -/
theorem window_subset286 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A2 X Y : Finset G}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y) :
    locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ))
      ⊆ (bohrSet hh.Γ ((1 + 2 * hh.η) * hh.ρ)).image
          (fun x => hh.θ + x) := by
  classical
  obtain ⟨hXC, hYBδ, _hX, _hY, _htrig, _hratioY, _hratioX⟩ := hh.hpair
  intro z hz
  obtain ⟨⟨u, v⟩, hp, hpz⟩ := Finset.mem_image.mp hz
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
  obtain ⟨x, hxX, y, hyY, hxy⟩ := mem_pairSum279.mp hu
  have hxC : x ∈ hh.C := hXC hxX
  rw [hh.hC_eq] at hxC
  obtain ⟨c, hcB, hcx⟩ := Finset.mem_image.mp hxC
  have hyB : y ∈ bohrSet hh.Γ (hh.η * hh.ρ) := by
    have h := hYBδ hyY
    rwa [hh.hBδ_eq] at h
  have hw : (-c + y + v) ∈ bohrSet hh.Γ ((1 + 2 * hh.η) * hh.ρ) := by
    have h1 : (-c) ∈ bohrSet hh.Γ hh.ρ := neg_mem_bohrSet hcB
    have h2 := add_mem_bohrSet h1 hyB
    have h3 := add_mem_bohrSet h2 hv
    have e : hh.ρ + hh.η * hh.ρ + hh.η * hh.ρ
        = (1 + 2 * hh.η) * hh.ρ := by ring
    rwa [e] at h3
  refine Finset.mem_image.mpr ⟨-c + y + v, hw, ?_⟩
  show hh.θ + (-c + y + v) = z
  have hcx' : hh.θ - c = x := hcx
  rw [← hpz, ← hxy, ← hcx']
  abel

/-- `|C| = |B_ρ|` at a preserved witness (translate image). -/
theorem card_C_eq286 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A2 X Y : Finset G}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y) :
    (hh.C.card : ℝ) = ((bohrSet hh.Γ hh.ρ).card : ℝ) := by
  classical
  have hcard : hh.C.card = (bohrSet hh.Γ hh.ρ).card := by
    rw [hh.hC_eq]
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    have h2 := congrArg (fun x : G => hh.θ - x) hab
    have e1 : hh.θ - (hh.θ - a) = a := by abel
    have e2 : hh.θ - (hh.θ - b) = b := by abel
    rw [e1, e2] at h2
    exact h2
  exact_mod_cast hcard

/-- **Window bound discharged** (`hWcard` of Sub372, `aB=1`):
`|X+Y+B_η| ≤ 2^1·|C|` at a preserved witness with
`IsRegularBohr hh.Γ hh.ρ`, `0 < hh.ρ`. Proof: the window lies in
`θ+B_{(1+2η)ρ}` (`window_subset286`); regularity at
`δ=2η=1/(800·#Γ)` gives
`|B_{(1+δ)ρ}| ≤ (1+100δ#Γ)|B_ρ| = (9/8)|B_ρ| ≤ 2|C|`. -/
theorem window_card_le286 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A2 X Y : Finset G}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y)
    (hreg : IsRegularBohr hh.Γ hh.ρ) (hρpos : 0 < hh.ρ) :
    ((locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ))).card : ℝ)
      ≤ (2 : ℝ) ^ 1 * (hh.C.card : ℝ) := by
  classical
  have hrpos : (0 : ℝ) < (hh.Γ.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hh.hΓ)
  have hrne : (hh.Γ.card : ℝ) ≠ 0 := ne_of_gt hrpos
  have hηpos : 0 < hh.η := by
    rw [hh.hη_eq]
    exact div_pos (by norm_num) (mul_pos (by norm_num) hrpos)
  have hδpos : (0 : ℝ) < 2 * hh.η := by linarith [hηpos]
  have hδle : 2 * hh.η ≤ 1 / (100 * (hh.Γ.card : ℝ)) := by
    have heq : 2 * hh.η = 1 / (800 * (hh.Γ.card : ℝ)) := by
      rw [hh.hη_eq]
      field_simp
      ring
    rw [heq]
    apply one_div_le_one_div_of_le
      (mul_pos (by norm_num) hrpos)
    have h := mul_le_mul_of_nonneg_right
      (show (100 : ℝ) ≤ 800 by norm_num) hrpos.le
    linarith [h]
  have hreg2 := (hreg (2 * hh.η) hδpos hδle).2
  have hfactor : 100 * (2 * hh.η) * (hh.Γ.card : ℝ) = 1 / 8 := by
    rw [hh.hη_eq]
    field_simp
    ring
  rw [hfactor] at hreg2
  have hreg2' : ((bohrSet hh.Γ ((1 + 2 * hh.η) * hh.ρ)).card : ℝ)
      ≤ 2 * ((bohrSet hh.Γ hh.ρ).card : ℝ) := by
    refine le_trans hreg2 ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have hinj : Function.Injective (fun x : G => hh.θ + x) := by
    intro a b hab
    have h2 := congrArg (fun x : G => x - hh.θ) hab
    have ea : (hh.θ + a) - hh.θ = a := by abel
    have eb : (hh.θ + b) - hh.θ = b := by abel
    rw [ea, eb] at h2
    exact h2
  have hcardle : (locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ))).card
      ≤ (bohrSet hh.Γ ((1 + 2 * hh.η) * hh.ρ)).card := by
    calc (locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ))).card
        ≤ ((bohrSet hh.Γ ((1 + 2 * hh.η) * hh.ρ)).image
            (fun x => hh.θ + x)).card :=
          Finset.card_le_card (window_subset286 hh)
      _ = (bohrSet hh.Γ ((1 + 2 * hh.η) * hh.ρ)).card :=
          Finset.card_image_of_injective _ hinj
  have hcardleR : ((locWindow279 X Y
        (bohrSet hh.Γ (hh.η * hh.ρ))).card : ℝ)
      ≤ ((bohrSet hh.Γ ((1 + 2 * hh.η) * hh.ρ)).card : ℝ) := by
    exact_mod_cast hcardle
  rw [pow_one, card_C_eq286 hh]
  linarith [hcardleR, hreg2']

/-- **Remaining local input `hFloc286`** (exact Sub372 form):
the local sublevel piece `F ∩ (X+Y+B_η)` is nonempty. Not
entailed by the stage-2 trigger average (which is consistent
with the average being `0`). -/
noncomputable def hFloc286 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A2 X Y : Finset G}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y) : Prop :=
  (locFloc279 A2 (1 / 16)
    (locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ)))).Nonempty

/-- **Remaining transport input `htrans286`** (Sub295 site fact
`k' ≤ 22k`, `prop89_bohr_of_niceness34_264`:522, at the forced
choice `k_in = 4(⌈d0+1⌉₊+1)`): not a field of
`Stage2Preserved279`, retained explicitly. -/
noncomputable def htrans286 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A2 X Y : Finset G}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y) (d0 : ℝ) : Prop :=
  (hh.k : ℝ) ≤ 22 * ((4 * (Nat.ceil (d0 + 1) + 1) : ℕ) : ℝ)

/-- **Local `hfit283` discharge** (pointwise, amended form): at a
preserved witness, modulo exactly `hFloc286`, `htrans286`, and
`hh.n ≤ 257` (window discharged by `window_card_le286`;
exponent/budget/η-fit by Sub384 `hfit279_discharge283` at
`aB=1`), the local exponent bound at `hh.k'`, the `^4` budget at
`DparLoc = ⌈2d·hh.k'+1⌉₊+1`, the local η-fit, and the window
bound hold, with `hh.n = 257` and `hh.k' = max hh.k 257`. -/
theorem hfit283_local_pointwise286 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A2 X Y : Finset G} {d0 : ℝ}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y)
    (hA2 : A2.Nonempty) (hd0 : 0 ≤ d0)
    (hdens : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / (Fintype.card G : ℝ))
    (hreg : IsRegularBohr hh.Γ hh.ρ) (hρpos : 0 < hh.ρ)
    (htrans : htrans286 hh d0) (hFloc : hFloc286 hh)
    (hmin : hh.n ≤ 257) :
    2 * hh.d * (hh.k' : ℝ) + 1 ≤ 522 * (d0 + 2) ^ 2
    ∧ (((Nat.ceil (2 * hh.d * (hh.k' : ℝ) + 1) + 1 : ℕ) : ℝ)
        + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8
    ∧ (1 : ℝ) / (2 : ℝ) ^ (Nat.ceil
          (2 * hh.d * (hh.k' : ℝ) + 1) + 1)
        ≤ (X.card : ℝ)
          / ((locL279 A2 (1 / 16)
              (locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ)))).card : ℝ)
    ∧ ((locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ))).card : ℝ)
        ≤ (2 : ℝ) ^ 1 * (hh.C.card : ℝ)
    ∧ hh.n = 257
    ∧ hh.k' = max hh.k 257 := by
  classical
  have hn_eq : hh.n = 257 :=
    le_antisymm hmin
      (Erdos787Analytic.Sub389Hfit283.preserved_n_ge_257284 hh).1
  have hk257 : hh.k' = max hh.k 257 := by
    rw [hh.hk'_eq, hn_eq]
  have hW := window_card_le286 hh hreg hρpos
  have hFloc' : (locFloc279 A2 (1 / 16)
      (locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ)))).Nonempty :=
    hFloc
  have hkin : (4 * (Nat.ceil (d0 + 1) + 1))
      = 4 * (Nat.ceil (d0 + 1) + 1) := rfl
  have hkbound : (hh.k : ℝ)
      ≤ 22 * ((4 * (Nat.ceil (d0 + 1) + 1) : ℕ) : ℝ) := htrans
  obtain ⟨hexp, hpow4, hηloc⟩ :=
    Erdos787Analytic.Sub384Hfit.hfit279_discharge283
      (k_in := 4 * (Nat.ceil (d0 + 1) + 1)) (aB := 1)
      hh hA2 hd0 hdens hkin hkbound hmin (by norm_num) hW hFloc'
  exact ⟨hexp, hpow4, hηloc, hW, hn_eq, hk257⟩

/-- **Amended local field `DblEtaFit286Loc`**: the
`DblEtaFit283` antecedents (transport/`hFloc` in place of the
global exponent hypotheses) with the local conclusion of
`hfit283_local_pointwise286`. -/
def DblEtaFit286Loc : Prop :=
  ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      0 ≤ d0 →
      ∀ {X Y : Finset (∀ i, ZMod (Ns' i))}
        (hh : Stage2Preserved279 A2 (1 / 4) X Y),
        hh.Γ = Γ → hh.ρ = ρ → htrans286 hh d0 → hFloc286 hh →
        hh.n ≤ 257 →
        2 * hh.d * (hh.k' : ℝ) + 1 ≤ 522 * (d0 + 2) ^ 2
        ∧ (((Nat.ceil (2 * hh.d * (hh.k' : ℝ) + 1) + 1 : ℕ) : ℝ)
            + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8
        ∧ (1 : ℝ) / (2 : ℝ) ^ (Nat.ceil
              (2 * hh.d * (hh.k' : ℝ) + 1) + 1)
            ≤ (X.card : ℝ)
              / ((locL279 A2 (1 / 16)
                  (locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ)))).card : ℝ)
        ∧ ((locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ))).card : ℝ)
            ≤ (2 : ℝ) ^ 1 * (hh.C.card : ℝ)
        ∧ hh.n = 257
        ∧ hh.k' = max hh.k 257

/-- **`hfit283_discharge286` (local field form)**:
`DblEtaFit286Loc`, proved from the pointwise core. Remaining
inputs at the `step280`/`step277` site are exactly `hFloc286`
(per-instance hypothesis of the field) and `htrans286`
(per-instance hypothesis; Sub295 site fact). -/
theorem hfit283_local_discharge286 : DblEtaFit286Loc := by
  intro r' Ns' instNs' Γ ρ A2 d0 _hprime _hinj hreg hρpos _hρle1 _hΓ1
    _hΓle hA2ne hdens hd0 X Y hh hΓeq hρeq htrans hFloc hmin
  haveI : ∀ i, NeZero (Ns' i) := instNs'
  have hreghh : IsRegularBohr hh.Γ hh.ρ := by
    rw [hΓeq, hρeq]
    exact hreg
  have hρposhh : 0 < hh.ρ := by
    rw [hρeq]
    exact hρpos
  exact hfit283_local_pointwise286 hh hA2ne hd0 hdens
    hreghh hρposhh htrans hFloc hmin

/-! ## §3. `hpof286`: amended produced-pair field + `X³` hlog + `sbound` -/

/-- **Initial-radius coefficient** at the 278 constant:
`Cρ286 := Lb272 K63_278 + 11` (Sub393 `rhoLog285_of_sandwich`
coefficient). -/
noncomputable def Crho286 : ℝ := Lb272 K63_278 + 11

/-- **`hlog286_discharge`** (`X³` form of Sub356 `hlog277`,
single-step coefficient form of Sub393 `hlog285_all`): from the
`^4` budget, `#Γ ≤ Rmax272`, the `+1` rank form at `(Γ∪Δ)`, the
sandwich lower bound `πδ/6 ≤ ρ` (`δ=(1/512)/(2rn)`,
`rn ≤ Rmax272`), and the uniform floor at `Dpar`,
`logb₂(2πR_Δ/ρ') ≤ Chlog285 (Lb+11) (Lb+4) Lb · (d0+2)³`,
all `d0 ≥ 0` (no `Lb272` threshold, no `d0 ≥ 30`). The `X²`
form is Sub393 `hlog285_all`; `X² ≤ X³` weakens it. The sandwich
hypothesis is the Sub301 form, **not** the exact Sub349 Ex73
slice form (lower endpoint can be `0` when some `m'ᵢ=0`). -/
theorem hlog286_discharge {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ Δ : Finset (AddChar G ℂ)} {ρ ρ' δ rn d0 : ℝ}
    {Dpar : ℕ}
    (hd0 : 0 ≤ d0)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hΓbound : (Γ.card : ℝ) ≤ Rmax272 K63_278 (d0 + 2))
    (hrank1 : ((Γ ∪ Δ).card : ℝ) + 1
      ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8)
    (hδpos : 0 < δ) (hrnpos : 0 < rn)
    (hρge : Real.pi * δ / 6 ≤ ρ) (hδeq : δ = (1 / 512) / (2 * rn))
    (hrnbound : rn ≤ Rmax272 K63_278 (d0 + 2))
    (hρpos : 0 < ρ) (hρ'pos : 0 < ρ') (hΓpos : 0 < (Γ.card : ℝ))
    (hfloor : ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
      / (8000000 * (Γ.card : ℝ) ^ 2
        * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))
      ≤ ρ') :
    Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) / ρ')
      ≤ Chlog285 Crho286 (Lb272 K63_278 + 4) (Lb272 K63_278)
          * (d0 + 2) ^ 3 := by
  have hρlog : Real.logb 2 (1 / ρ)
      ≤ Crho286 * (d0 + 2) ^ 2 :=
    Erdos787Analytic.Sub393Hfit283.rhoLog285_of_sandwich
      hd0 hδpos hrnpos hρge hδeq hrnbound
  have hRlog : Real.logb 2
        (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
      ≤ (Lb272 K63_278 + 4) * (d0 + 2) ^ 2 :=
    Erdos787Analytic.Sub393Hfit283.logb_rank285_all
      hd0 hΓbound hrank1
  have hrlog : Real.logb 2 (Γ.card : ℝ)
      ≤ (Lb272 K63_278) * (d0 + 2) ^ 2 :=
    Erdos787Analytic.Sub393Hfit283.logb_card285_all
      hd0 hΓpos hΓbound
  have hRpos : (0 : ℝ) < (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) := by positivity
  have hlog2 := Erdos787Analytic.Sub393Hfit283.hlog285_all
    hd0 hpow4 hρlog hRlog hrlog hρpos hρ'pos hΓpos hRpos hfloor
  have hX1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hX23 : (d0 + 2) ^ 2 ≤ (d0 + 2) ^ 3 :=
    pow_le_pow_right₀ hX1 (by norm_num)
  have hChlognn : (0 : ℝ)
      ≤ Chlog285 Crho286 (Lb272 K63_278 + 4) (Lb272 K63_278) := by
    unfold Chlog285 Crho286
    have h := Lb272_nonneg K63_278
    linarith [h]
  refine le_trans hlog2 ?_
  exact mul_le_mul_of_nonneg_left hX23 hChlognn

/-- **`sbound286` consumption** (Sub356 `sbound_le_of_hlog277`
at the `X³` hlog): exponent domination at degree `^11`,
`^3` in the `Cd2` term. Enlarging `C10` does not lower the
degree (Sub356 §3); the record exponent must be amended. -/
theorem sbound286_of_hlog286 {C10 Cd2 Cr Chlog d0 ρ' N : ℝ}
    {K63 : ℕ} {r' R : ℕ}
    (hρ' : 0 < ρ') (hRpos : 0 < R) (hN : 0 ≤ N) (hd0 : 0 ≤ d0)
    (hChlog : 0 ≤ Chlog)
    (hC10 : (Chlog + 1) * (K63 : ℝ) ≤ C10) (hCd2 : Chlog + 1 ≤ Cd2)
    (hCr : 0 ≤ Cr)
    (hR : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ')
      ≤ Chlog * (d0 + 2) ^ 3) :
    N * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 11
        + Cd2 * (d0 + 2) ^ 3 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
      ≤ (ρ' / (4 * Real.pi * (R : ℝ))) ^ R * N :=
  Erdos787Analytic.Sub356HlogInv.sbound_le_of_hlog277
    hρ' hRpos hN hd0 hChlog hC10 hCd2 hCr hR hlog

/-- Enlarged constants at any prescribed bound (in particular
`(Chlog286+1)·K63_278 ≤ C10`, `Chlog286+1 ≤ Cd2`): take the
maxima directly (Sub316 `exists_kmInputs268_ge268` gives the
record form `KmInputs268` at the same bound). -/
theorem exists_constants286 :
    ∃ C10 Cd2 Cr : ℝ,
      (Chlog285 Crho286 (Lb272 K63_278 + 4) (Lb272 K63_278) + 1)
          * (K63_278 : ℝ) ≤ C10
        ∧ Chlog285 Crho286 (Lb272 K63_278 + 4) (Lb272 K63_278) + 1 ≤ Cd2
        ∧ 0 ≤ Cr :=
  ⟨(Chlog285 Crho286 (Lb272 K63_278 + 4) (Lb272 K63_278) + 1)
      * (K63_278 : ℝ),
    Chlog285 Crho286 (Lb272 K63_278 + 4) (Lb272 K63_278) + 1, 0,
    le_rfl, le_rfl, le_rfl⟩

/-- **Amended progression field `DblEtaPof286`**: the
`DblEtaPof283` instance antecedents (verbatim `hexp` included),
plus Eta, `#Γ ≤ Rmax272 K63_278 (d0+2)`,
`logb₂(1/ρ) ≤ Crho286·(d0+2)²`, and the weak ∀`Δ`
nonempty-progression supply; conclusion is the *produced-pair*
form (one h85 output `(Δ,ρ')`, Sub330/Sub385 `^4` package)
carrying a strong progression at the enlarged `Chlog285`
constants with exponent `^10`. All `d0 ≥ 0`. -/
def DblEtaPof286 : Prop :=
  ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      0 ≤ d0 →
      ∀ {X Y : Finset (∀ i, ZMod (Ns' i))}
        (hh : Stage2Preserved279 A2 (1 / 4) X Y),
        hh.Γ = Γ → hh.ρ = ρ → 0 < hh.η → hh.η * ρ ≤ 2 →
        0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
          + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)) →
        2 * hh.d * (hh.k' : ℝ) + 1
          + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
          ≤ 522 * (d0 + 2) ^ 2 →
        (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) →
        (Γ.card : ℝ) ≤ Rmax272 K63_278 (d0 + 2) →
        Real.logb 2 (1 / ρ) ≤ Crho286 * (d0 + 2) ^ 2 →
        (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
          0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
          ∃ P : Finset (∀ i, ZMod (Ns' i)), P.Nonempty
            ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ') →
        ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ)
          (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
          (θ' : ∀ i, ZMod (Ns' i)),
          0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ ∪ Δ) ρ'
          ∧ IsProperProg262 P r'' ∧ P.Nonempty
          ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ'
          ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ')
          ∧ (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8
          ∧ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
              * (2 : ℝ) ^ (-(((Chlog285 Crho286 (Lb272 K63_278 + 4)
                    (Lb272 K63_278) + 1) * (K63_278 : ℝ)) * (d0 + 2) ^ 10
                + (Chlog285 Crho286 (Lb272 K63_278 + 4)
                    (Lb272 K63_278) + 1)
                  * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                + (0 : ℝ) * ((r' : ℝ) + 1)
                  * Real.logb 2 ((r' : ℝ) + 1)))
            ≤ (P.card : ℝ)

/-- **`hpof283_discharge286`** — the amended field
`DblEtaPof286`, proved by Sub393 `hpof285_at_m1a_produced` at
`Cρ := Crho286` (all `d0 ≥ 0`; the ∀`Δ` floor/rank inputs of
Sub389 are instantiated at the h85-produced `(Δ,ρ')` inside
that theorem, via Sub385 `m1a_closed277_repaired`). -/
theorem hpof283_discharge286 : DblEtaPof286 := by
  intro r' Ns' instNs' Γ ρ A2 d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdens hd0 X Y hh hΓeq hρeq hηpos hηρ2 hexp0 hexp hEta
    hΓbound hρlogC hPofWeak
  haveI : ∀ i, NeZero (Ns' i) := instNs'
  have hCρ : (0 : ℝ) ≤ Crho286 := by
    unfold Crho286
    have h := Lb272_nonneg K63_278
    linarith [h]
  exact Erdos787Analytic.Sub393Hfit283.hpof285_at_m1a_produced
    (Cρ := Crho286)
    hprime hinj hreg hρpos hρle1 hΓ1 hΓle hA2ne hdens hd0 hCρ
    hh hΓeq hρeq hηpos hηρ2 hexp0 hexp hEta hΓbound hρlogC hPofWeak

/-- **`hpof286_at_instance_of_sandwich286`**: the produced-pair
amended conclusion with the `logb₂(1/ρ)` input discharged from
the sandwich lower bound (Sub393 `rhoLog285_of_sandwich`,
coefficient `Crho286`, all `d0 ≥ 0`). Remaining inputs exactly:
the field antecedents, Eta, `#Γ ≤ Rmax272`, the weak
progression supply, and the sandwich site bundle
(`πδ/6 ≤ ρ`, `δ=(1/512)/(2rn)`, `rn ≤ Rmax272`). -/
theorem hpof286_at_instance_of_sandwich286
    {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 δ rn : ℝ}
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (hreg : IsRegularBohr Γ ρ) (hρpos : 0 < ρ) (hρle1 : ρ ≤ 1)
    (hΓ1 : 1 ≤ Γ.card) (hΓle : (Γ.card : ℝ) ≤ (r' : ℝ))
    (hA2 : A2.Nonempty)
    (hdens : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ))
    (hd0 : 0 ≤ d0)
    {X Y : Finset (∀ i, ZMod (Ns' i))}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y)
    (hΓeq : hh.Γ = Γ) (hρeq : hh.ρ = ρ) (hηpos : 0 < hh.η)
    (hηρ2 : hh.η * ρ ≤ 2)
    (hexp0 : 0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)))
    (hexp : 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
      ≤ 522 * (d0 + 2) ^ 2)
    (hEta : (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hΓbound : (Γ.card : ℝ) ≤ Rmax272 K63_278 (d0 + 2))
    (hδpos : 0 < δ) (hrnpos : 0 < rn)
    (hρge : Real.pi * δ / 6 ≤ ρ) (hδeq : δ = (1 / 512) / (2 * rn))
    (hrnbound : rn ≤ Rmax272 K63_278 (d0 + 2))
    (hPofWeak : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ∃ P : Finset (∀ i, ZMod (Ns' i)), P.Nonempty
        ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ') :
    ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ)
      (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
      (θ' : ∀ i, ZMod (Ns' i)),
      0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ ∪ Δ) ρ'
      ∧ IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ'
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ')
      ∧ (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8
      ∧ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
          * (2 : ℝ) ^ (-(((Chlog285 Crho286 (Lb272 K63_278 + 4)
                (Lb272 K63_278) + 1) * (K63_278 : ℝ)) * (d0 + 2) ^ 10
            + (Chlog285 Crho286 (Lb272 K63_278 + 4)
                (Lb272 K63_278) + 1)
              * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
            + (0 : ℝ) * ((r' : ℝ) + 1)
              * Real.logb 2 ((r' : ℝ) + 1)))
        ≤ (P.card : ℝ) := by
  have hρlogC : Real.logb 2 (1 / ρ) ≤ Crho286 * (d0 + 2) ^ 2 :=
    Erdos787Analytic.Sub393Hfit283.rhoLog285_of_sandwich
      hd0 hδpos hrnpos hρge hδeq hrnbound
  have hCρ : (0 : ℝ) ≤ Crho286 := by
    unfold Crho286
    have h := Lb272_nonneg K63_278
    linarith [h]
  exact Erdos787Analytic.Sub393Hfit283.hpof285_at_m1a_produced
    (Cρ := Crho286)
    hprime hinj hreg hρpos hρle1 hΓ1 hΓle hA2
    hdens hd0 hCρ hh hΓeq hρeq hηpos hηρ2 hexp0 hexp hEta
    hΓbound hρlogC hPofWeak

end Erdos787Analytic.Sub400Hfit283Full

-- Upstream evidence checks (verbatim shapes consumed above).
#check @Erdos787Analytic.Sub395Capstone12.DblEtaFit283
#check @Erdos787Analytic.Sub395Capstone12.DblEtaPof283
#check @Erdos787Analytic.Sub395Capstone12.KmInputs282
#check @Erdos787Analytic.Sub393Hfit283.hfit285_pointwise
#check @Erdos787Analytic.Sub393Hfit283.hpof285_at_m1a_produced
#check @Erdos787Analytic.Sub393Hfit283.hlog285_all
#check @Erdos787Analytic.Sub393Hfit283.rhoLog285_of_sandwich
#check @Erdos787Analytic.Sub372RankCap.eta_loc_ge279
#check @Erdos787Analytic.Sub372RankCap.Dpar279_pow4_le279
#check @Erdos787Analytic.Sub372RankCap.card_le_pow_mul_of_stage2_279
#check @Erdos787Analytic.Sub356HlogInv.sbound_le_of_hlog277
#check @Erdos787Analytic.Sub344EtaFit.budget_fit274
#check @Erdos787Analytic.Sub330M1aResid.h85_package271

#print axioms Erdos787Analytic.Sub400Hfit283Full.pow_two_le_pow32_286
#print axioms Erdos787Analytic.Sub400Hfit283Full.kin_choice_pow286
#print axioms Erdos787Analytic.Sub400Hfit283Full.exponent_local_le522_286
#print axioms Erdos787Analytic.Sub400Hfit283Full.hfit283_discharge286
#print axioms Erdos787Analytic.Sub400Hfit283Full.window_card_le286
#print axioms Erdos787Analytic.Sub400Hfit283Full.hfit283_local_pointwise286
#print axioms Erdos787Analytic.Sub400Hfit283Full.hfit283_local_discharge286
#print axioms Erdos787Analytic.Sub400Hfit283Full.hlog286_discharge
#print axioms Erdos787Analytic.Sub400Hfit283Full.hpof283_discharge286
#print axioms Erdos787Analytic.Sub400Hfit283Full.hpof286_at_instance_of_sandwich286
