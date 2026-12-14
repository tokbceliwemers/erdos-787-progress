import Erdos787Analytic.Sub318Ss51Forall
import Erdos787Analytic.Sub321M45

/-!
# Sub270: (Dbl) `∃ K ≤ 2^Dpar, |A+B| ≤ K|A|` and (Eta) `|M| ≤ |L|`
# upstream for `Sub318Ss51Forall.hB1ss51_of_ss51_unconditional`

Scratch only: `C:\Temp\opencode\sub270_dblEta.lean`
(+ report `C:\Temp\opencode\sub270_dblEta.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub270_dblEta.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub326DblEta`.
Imports `Sub318Ss51Forall` / `Sub321M45` only (transitively Sub317,
Sub312, Sub316, Sub299, Sub298).

## Exact forms consumed (`Sub318Ss51Forall.hB1ss51_of_ss51_unconditional`,
lines 245-306; field `KmInputs265.hB1ss51` + two extra hypotheses)

* (Dbl) `∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2:ℝ)^Dpar ∧
  ((sumset265 A (bohrSet Γ₀ ρ0)).card : ℝ) ≤ K * (A.card : ℝ)`
  (Sub318 line 253-254) — the doubling hypothesis of Sub317
  `LpSampling267` (`Sub311SsP` lines 375-388: `|A+S| ≤ K|A|` with
  `S = bohrSet Γ₀ ρ`, `sumset265` from `Sub299Ss51` line 336),
  consumed by `ss51_unconditional268` (`Sub317Sampling` 2093-2105).
* (Eta) `(M.card : ℝ) ≤ (L.card : ℝ)` (Sub318 line 256) — the
  `hηle : |M| ≤ |L|` hypothesis of `ss51_unconditional268`
  (equivalently `η = |M|/|L| ≤ 1`, needed for `p = 3 log (2/η) ≥ 2`).

Consumption sites (the only in-tree instantiations of the
`hSS51`/`hB1ss51` ∀-form):
* `Sub312Bridges.stage3_prog267` lines 1077-1079 and
  `Sub316B3.stage3_core268` lines 922-924: each calls `hSS51` exactly
  once, with `A := A2` (ambient set), `M := Mm`, `L := Ll`,
  `∃K` supplied trivially by `K = 1` (Sub312 lines 1075-1076;
  Sub316 `exists_params268`), and the η-fit `2^{-Dpar} ≤ |Mm|/|Ll|`
  with `(Dpar:ℝ) ≤ d0`.
* `Sub322KmRecord2.step269` line 929 passes `(h.hB1ss51 hRelG)` as the
  `hSS51` argument to `hB3stage3` (KmInputs269 field, lines 360-369);
  the density hypothesis available at that B3-field level is
  `(2:ℝ)^{-(d0+1)} ≤ |A2|/|G|` (lines 306-307).  NOT available in
  `stage3_core268` as stated (only `A2.Nonempty`).
* Stage-2 identification (`Sub321M45` line 488, `Sub312Bridges.
  stage2_ratio267`): `(Mm, Ll) = (X, Y)` with `X ⊆ C`, `Y ⊆ Bδ`,
  ratios `½·2^{-2dk'} ≤ |Y|/|Bδ|`, `≤ |X|/|C|` (`Stage2Pair269`),
  and stage-1 `|Bδ| ≤ |C|` (`Sub321M45.stage1_strong269`).

## What is proved here

* `Dbl269` (density route, the one that applies at the call site):
  `A` nonempty with `(2:ℝ)^{-(d0+1)} ≤ |A|/|G|` and `d0+1 ≤ (Dpar:ℝ)`
  gives (Dbl) with `K = (2:ℝ)^Dpar`, for *any* finset `B`
  (`|A+B| ≤ |G| ≤ 2^{d0+1}|A|`).  At the call site take
  `Dpar := ⌈d0⌉₊ + 1` (`d0+1 ≤ (Dpar:ℝ) ≤ d0+2`).
* `dbl269_of_bohr_cover269` / `dbl269_of_bohr_factor_two269`
  (the Sub321 route requested): conditional on
  `Y ⊆ Bohr(Γ,δr)`, `2^{-D}|Bohr(Γ,r)| ≤ |Y|`, `ρ ≤ 2r` (resp. `2^m r`),
  `δ ≤ 2` (resp. `2^m`), `4r ≤ 1` (resp. `2^{m+1}r ≤ 1`), and `0 ≤ D`:
  (Dbl) with `K = (2:ℝ)^{D+8·#Γ}` (resp. `(2:ℝ)^{D+4·#Γ·(m+1)}`) and
  `Dpar := ⌈D+8·#Γ⌉₊` (resp. `⌈D+4·#Γ·(m+1)⌉₊`), from
  `Sub321M45.doubling_bohr_factor_two269` /
  `doubling_bohr_cover269`.  FLAG: at the stage-3 call site the
  doubled set is `A := A2`, arbitrary — `A2 ⊆ Bohr(Γ₀,δr)` and the
  stage-2 ratio for `A2` are not available (the stage-2 ratio is for
  `X, Y`, i.e. `Mm, Ll`, not for `A2`), and `D+8·#Γ ≤ d0` is not
  available either.  This route is therefore conditional; the
  density route above is the applicable one.
* `Eta269` (stage-1 type, the assignment's intended implication):
  `M ⊆ Bδ`, `(Bδ.card:ℝ) ≤ (C.card:ℝ)`, `C ⊆ L` ⟹ `|M| ≤ |L|`.
  FLAG: at the actual call site `(Mm,Ll) = (X,Y)`, `X ⊆ C` and
  `Y ⊆ Bδ`, so `C ⊆ Ll` fails (it is reversed); see
  `eta269_stage2pair269`: stage-2 + `|Bδ| ≤ |C|` gives
  `|Y| ≤ |C|`, `|X| ≤ |C|` and `|X|/|Y| ≥ 2^{-(2dk'+1)}`, but NOT
  `|X| ≤ |Y|` (cardinal clauses are satisfied e.g. by
  `|C|=|Bδ|=100`, `q=1/100`, `|X|=100`, `|Y|=1`).  The combined
  stage-2 discharge therefore takes `|X| ≤ |Y|` as an explicit
  hypothesis; `ss51Output264_swap269` supplies the swapped form
  (smaller set first) when `|Y| ≤ |X|`, at the cost of the swapped
  η-fit, which needs a `|Bδ|/|C|` lower bound that
  `stage1_strong269`'s statement does not retain.
* `hB1ss51_discharge269`: the combined discharge in the exact
  KmInputs269-field shape (`Sub322KmRecord2` lines 228-238) plus
  explicit (Dbl) and (Eta), at `Css = Css269 = 49152013`, proved
  from Sub318's own public lemmas (`dexp_bound269`,
  `log_two_div_bounds269`, `log_two_mul_bounds269`,
  `ss51Output264_mono_eps269`) + `ss51_unconditional268`.
  FLAG: Sub318's theorem itself cannot be applied verbatim at the
  step269 site, because its (unused) argument
  `∃ c₀ c₁ > 0, RelTransfer264 (G:=G) c₀ c₁` is *false* for
  `G = Fin 18 → ZMod 4` for all `c₀ c₁`
  (`Sub306FibreLemma.not_relTransfer264_counterexample`), while the
  269 record replaced it by the proved `RelPerStep269`.  The proof
  below is Sub318's with that argument dropped (it is never used).
* `stage3_call_discharge269` / `stage3_call_discharge269_stage2`:
  the step269/stage3 call-site instantiations (`A := A2` with the
  B3-field density, `Dpar := ⌈d0⌉₊+1`, `(Mm,Ll) = (X,Y)` in the
  stage-2 version, η-fit proved from
  `eta269_stage2pair269`/`eta_ge_of_stage2Pair269` under the fit
  `2dk'+1 ≤ ⌊d0⌋₊`).
* `rank_allowance269_bigDpar`: budget reconciliation for
  `Dpar := ⌈d0⌉₊+1 ≤ d0+2 > d0`.  Sub312 `rankBudget267` /
  Sub318 `rank_allowance269` assume `(Dpar:ℝ) ≤ d0`; with
  `(Dpar:ℝ) ≤ d0+2` one has `(Dpar+2)^6 ≤ 64·(d0+2)^8`, and the
  same condition `512·Css+16 ≤ K63` still gives
  `4·(2·Css·(Dpar+2)^6 + 4 log 2) + 1 ≤ K63·(d0+2)^8`
  (the factor `64` is exactly the slack `512 = 8·64` in the
  `K63 ≥ 512·Css+16` hypothesis).  So `Css269` is unchanged;
  only the `Dpar ≤ d0` hypothesis of the rank-budget lemmas is
  relaxed to `Dpar ≤ d0+2`.  FLAG: `stage3_prog267` /
  `stage3_core268` as stated still take `(Dpar:ℝ) ≤ d0` and use
  `rankBudget267` with it; discharging them at
  `Dpar := ⌈d0⌉₊+1` requires replacing that hypothesis by
  `≤ d0+2` and `rank_allowance269_bigDpar` (one-line change in
  each proof, not done here — scratch only).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub318Ss51Forall
open Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub298CrootSisask

namespace Erdos787Analytic.Sub326DblEta

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. (Dbl) — density route (applicable at the stage-3 call site) -/

/-- **(Dbl269), density route**: if `A` is nonempty of density
`≥ 2^{-(d0+1)}` in `G` (`d0 ≥ 0`) and `d0+1 ≤ (Dpar:ℝ)`, then for
*every* finset `B ⊆ G` (at the call site `B = bohrSet Γ₀ ρ0`),
`|A+B| ≤ 2^{Dpar}|A|` with `K := (2:ℝ)^Dpar` — exactly the (Dbl)
hypothesis consumed by `Sub318Ss51Forall.hB1ss51_of_ss51_unconditional`
(Sub318 lines 253-254), which itself feeds Sub317
`ss51_unconditional268` (`|A+B| ≤ K|A|`, `B = bohrSet Γ₀ ρ`).
Proof: `|A+B| ≤ |G| ≤ 2^{d0+1}|A| ≤ 2^{Dpar}|A|`.  No regularity of
`B`, no containment `A ⊆ B`, and no stage-2 ratio for `A` are used
(the stage-2 ratio concerns `Mm, Ll`, not the doubled set `A`). -/
theorem Dbl269 {A B : Finset G} {d0 : ℝ} {Dpar : ℕ}
    (hd0 : 0 ≤ d0) (hA : A.Nonempty)
    (hdens : (2 : ℝ) ^ (-(d0 + 1)) ≤ (A.card : ℝ) / (Fintype.card G : ℝ))
    (hDpar : d0 + 1 ≤ (Dpar : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
      ((sumset265 A B).card : ℝ) ≤ K * (A.card : ℝ) := by
  classical
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hApos : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  -- Density in product form: `2^{-(d0+1)}·|G| ≤ |A|`.
  have hprod : (2 : ℝ) ^ (-(d0 + 1)) * (Fintype.card G : ℝ) ≤ (A.card : ℝ) :=
    (le_div_iff₀ hGpos).mp hdens
  -- Hence `|G| ≤ 2^{d0+1}·|A|`.
  have hGle : (Fintype.card G : ℝ)
      ≤ (2 : ℝ) ^ (d0 + 1) * (A.card : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (d0 + 1) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hmul := mul_le_mul_of_nonneg_left hprod hpos.le
    have heq : (2 : ℝ) ^ (d0 + 1)
        * ((2 : ℝ) ^ (-(d0 + 1)) * (Fintype.card G : ℝ))
        = (Fintype.card G : ℝ) := by
      rw [← mul_assoc, ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
      simp
    rw [heq] at hmul
    exact hmul
  -- `2^{d0+1} ≤ 2^{Dpar}` (nat power) since `d0+1 ≤ (Dpar:ℝ)`.
  have hpowle : (2 : ℝ) ^ (d0 + 1) ≤ (2 : ℝ) ^ Dpar := by
    have h1 : (2 : ℝ) ^ (d0 + 1)
        ≤ (2 : ℝ) ^ ((Dpar : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hDpar
    rwa [Real.rpow_natCast] at h1
  have hcardle : ((sumset265 A B).card : ℝ) ≤ (Fintype.card G : ℝ) := by
    have h := Finset.card_le_univ (sumset265 A B)
    exact_mod_cast h
  refine ⟨(2 : ℝ) ^ Dpar, by positivity,
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2), le_rfl, ?_⟩
  calc ((sumset265 A B).card : ℝ) ≤ (Fintype.card G : ℝ) := hcardle
    _ ≤ (2 : ℝ) ^ (d0 + 1) * (A.card : ℝ) := hGle
    _ ≤ (2 : ℝ) ^ Dpar * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_right hpowle hApos.le

/-- `Dpar := ⌈d0⌉₊ + 1` satisfies the two estimates used below:
`d0+1 ≤ (Dpar:ℝ)` (for `Dbl269`) and `(Dpar:ℝ) ≤ d0+2` (for the
rank allowance `rank_allowance269_bigDpar`). -/
theorem ceil_add_one_bounds269 {d0 : ℝ} (hd0 : 0 ≤ d0) :
    d0 + 1 ≤ ((Nat.ceil d0 + 1 : ℕ) : ℝ)
      ∧ ((Nat.ceil d0 + 1 : ℕ) : ℝ) ≤ d0 + 2 := by
  have hceil : d0 ≤ (Nat.ceil d0 : ℝ) := Nat.le_ceil d0
  have hceil2 : (Nat.ceil d0 : ℝ) < d0 + 1 := Nat.ceil_lt_add_one hd0
  push_cast
  constructor <;> linarith

/-! ## §2. (Dbl) — Sub321 covering route (conditional) -/

/-- **(Dbl) via Sub321 covering** (`doubling_bohr_cover269`):
under that theorem's hypotheses (`Y ⊆ Bohr(Γ,δr)`,
`2^{-D}|Bohr(Γ,r)| ≤ |Y|`, `ρ ≤ 2^m·r`, `δ ≤ 2^m`, `2^{m+1}r ≤ 1`)
and `0 ≤ D`, (Dbl) holds with `K = (2:ℝ)^{D+4·#Γ·(m+1)}` and
`Dpar := ⌈D+4·#Γ·(m+1)⌉₊`.  Note `sumset265 Y (bohrSet Γ ρ)` is
definitionally Sub321's `(Y ×ˢ bohrSet Γ ρ).image (·+·)`. -/
theorem dbl269_of_bohr_cover269 {Γ : Finset (AddChar G ℂ)}
    {r ρ δ D : ℝ} {Y : Finset G}
    (hrpos : 0 < r) (hδpos : 0 < δ)
    (hYsub : Y ⊆ bohrSet Γ (δ * r))
    (hratio : (2 : ℝ) ^ (-D) * ((bohrSet Γ r).card : ℝ) ≤ (Y.card : ℝ))
    (m : ℕ) (hρle : ρ ≤ (2 : ℝ) ^ m * r) (hδle_m : δ ≤ (2 : ℝ) ^ m)
    (hlem : (2 : ℝ) ^ (m + 1) * r ≤ 1) (hDnn : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ 1 ≤ K
      ∧ K ≤ (2 : ℝ) ^ (Nat.ceil (D + 4 * (Γ.card : ℝ) * ((m : ℝ) + 1)))
      ∧ ((sumset265 Y (bohrSet Γ ρ)).card : ℝ) ≤ K * (Y.card : ℝ) := by
  classical
  have h := doubling_bohr_cover269 hrpos hδpos hYsub hratio m hρle hδle_m hlem
  set E : ℝ := D + 4 * (Γ.card : ℝ) * ((m : ℝ) + 1) with hEdef
  have hEnn : 0 ≤ E := by
    rw [hEdef]
    have h1 : (0 : ℝ) ≤ 4 * (Γ.card : ℝ) * ((m : ℝ) + 1) := by positivity
    linarith
  have hKle : (2 : ℝ) ^ E
      ≤ (2 : ℝ) ^ (Nat.ceil E) := by
    have h1 : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ ((Nat.ceil E : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil E)
    rwa [Real.rpow_natCast] at h1
  exact ⟨(2 : ℝ) ^ E, Real.rpow_pos_of_pos (by norm_num) _,
    Real.one_le_rpow (by norm_num) hEnn, hKle, h⟩

/-- **(Dbl) via Sub321 factor-two** (`doubling_bohr_factor_two269`):
under `Y ⊆ Bohr(Γ,δr)`, `2^{-D}|Bohr(Γ,r)| ≤ |Y|`, `ρ ≤ 2r`,
`δ ≤ 2`, `4r ≤ 1`, `0 ≤ D`: (Dbl) with
`K = (2:ℝ)^{D+8·#Γ}` and `Dpar := ⌈D+8·#Γ⌉₊`
(the `m = 1` exponent `D+8d` requested in the assignment). -/
theorem dbl269_of_bohr_factor_two269 {Γ : Finset (AddChar G ℂ)}
    {r ρ δ D : ℝ} {Y : Finset G}
    (hrpos : 0 < r) (hδpos : 0 < δ)
    (hYsub : Y ⊆ bohrSet Γ (δ * r))
    (hratio : (2 : ℝ) ^ (-D) * ((bohrSet Γ r).card : ℝ) ≤ (Y.card : ℝ))
    (hρle : ρ ≤ 2 * r) (hδle2 : δ ≤ 2) (h4r : 4 * r ≤ 1) (hDnn : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ 1 ≤ K
      ∧ K ≤ (2 : ℝ) ^ (Nat.ceil (D + 8 * (Γ.card : ℝ)))
      ∧ ((sumset265 Y (bohrSet Γ ρ)).card : ℝ) ≤ K * (Y.card : ℝ) := by
  classical
  have h := doubling_bohr_factor_two269 hrpos hδpos hYsub hratio hρle hδle2 h4r
  set E : ℝ := D + 8 * (Γ.card : ℝ) with hEdef
  have hEnn : 0 ≤ E := by
    rw [hEdef]
    have h1 : (0 : ℝ) ≤ 8 * (Γ.card : ℝ) := by positivity
    linarith
  have hKle : (2 : ℝ) ^ E
      ≤ (2 : ℝ) ^ (Nat.ceil E) := by
    have h1 : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ ((Nat.ceil E : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil E)
    rwa [Real.rpow_natCast] at h1
  exact ⟨(2 : ℝ) ^ E, Real.rpow_pos_of_pos (by norm_num) _,
    Real.one_le_rpow (by norm_num) hEnn, hKle, h⟩

/-! ## §3. (Eta) — stage-1 type and stage-2 pair -/

/-- **(Eta269), stage-1 type**: `M ⊆ Bδ` (the `Bδ`-type, i.e.
`Bδ`-sifted set), `|Bδ| ≤ |C|` (retained by
`Sub321M45.stage1_strong269`), and `C ⊆ L` (the `C`-type set
contains the stage-1 `C`) give `|M| ≤ |L|` — the exact (Eta)
hypothesis consumed by Sub318 (line 256) /
`ss51_unconditional268` (`hηle`).  The `C ⊆ L` hypothesis is
essential and explicit: at the stage-2 call site `L := Y ⊆ Bδ`
does *not* contain `C` (see `eta269_stage2pair269`). -/
theorem Eta269 {M L Bδ C : Finset G}
    (hMsub : M ⊆ Bδ) (hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ))
    (hCsub : C ⊆ L) :
    (M.card : ℝ) ≤ (L.card : ℝ) := by
  have h1 : (M.card : ℝ) ≤ (Bδ.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hMsub
  have h2 : (C.card : ℝ) ≤ (L.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hCsub
  linarith

/-- **Stage-2 pair cardinal consequences** (`eta269_stage2pair269`):
for `Stage2Pair269 A ε0 Bδ C X Y d k'` with `|Bδ| ≤ |C|`
(the `(Mm,Ll) = (X,Y)` identification of `stage3_core268`):
`|Y| ≤ |C|`, `|X| ≤ |C|`, and the η lower bound
`2^{-(2dk'+1)} ≤ |X|/|Y|` (`eta_ge_of_stage2Pair269`, Sub321).
Note this does *not* give `|X| ≤ |Y|`: the cardinal clauses
(`X ⊆ C`, `Y ⊆ Bδ`, `|Bδ| ≤ |C|`, both ratio clauses with
`q = ½·2^{-2dk'}`) are satisfied by `|C|=|Bδ|=100`, `q=1/100`,
`|X|=100`, `|Y|=1`, where `|X| > |Y|`.  Hence (Eta) at
`(M,L) = (X,Y)` needs the extra hypothesis `|X| ≤ |Y|` supplied
explicitly in `stage3_call_discharge269_stage2` (or the swapped
form via `ss51Output264_swap269`). -/
theorem eta269_stage2pair269 {A : Finset G} {ε0 : ℝ}
    {Bδ C X Y : Finset G} {d : ℝ} {k' : ℕ}
    (hpair : Stage2Pair269 A ε0 Bδ C X Y d k')
    (hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ)) :
    (Y.card : ℝ) ≤ (C.card : ℝ) ∧ (X.card : ℝ) ≤ (C.card : ℝ)
      ∧ (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1))
        ≤ (X.card : ℝ) / (Y.card : ℝ) := by
  have hpair' := hpair
  obtain ⟨hXC, hYBδ, _hX, _hY, _htrig, _hrY, _hrX⟩ := hpair
  have hYle : (Y.card : ℝ) ≤ (Bδ.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hYBδ
  have hXle : (X.card : ℝ) ≤ (C.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hXC
  exact ⟨le_trans hYle hBC, hXle, eta_ge_of_stage2Pair269 hpair' hBC⟩

/-- **η-fit at the enlarged `Dpar := ⌈d0⌉₊+1`**: under the stage-2
fit `2dk'+1 ≤ ⌊d0⌋₊` (`exists_Dpar_of_stage2Pair269`'s hypothesis,
Sub321), `2^{-Dpar} ≤ |X|/|Y|` at `Dpar = ⌈d0⌉₊+1` — the η-fit
hypothesis of `hB1ss51_discharge269` at this `Dpar`. -/
theorem eta269_fit_at_bigDpar269 {A : Finset G} {ε0 d0 : ℝ}
    {Bδ C X Y : Finset G} {d : ℝ} {k' : ℕ}
    (hd0 : 0 ≤ d0)
    (hpair : Stage2Pair269 A ε0 Bδ C X Y d k')
    (hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ))
    (hfit : 2 * d * (k' : ℝ) + 1 ≤ (Nat.floor d0 : ℝ)) :
    (1 : ℝ) / (2 : ℝ) ^ (Nat.ceil d0 + 1)
      ≤ (X.card : ℝ) / (Y.card : ℝ) := by
  have heta := eta_ge_of_stage2Pair269 hpair hBC
  have e1 : (1 : ℝ) / (2 : ℝ) ^ (Nat.ceil d0 + 1)
      = (2 : ℝ) ^ (-((Nat.ceil d0 + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  rw [e1]
  refine le_trans ?_ heta
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hfloor : (Nat.floor d0 : ℝ) ≤ (Nat.ceil d0 + 1 : ℕ) := by
    have h1 : (Nat.floor d0 : ℝ) ≤ d0 := Nat.floor_le hd0
    have h2 : d0 ≤ (Nat.ceil d0 : ℝ) := Nat.le_ceil d0
    push_cast
    linarith
  linarith [hfit, hfloor]

/-- **Swapped `Ss51Output264`**: the output for `(M, L)` with
`|M| ≤ |L|` implies the output for `(L, M)` (same `T`, same
`Dexp`): the triple convolution commutes
(`triple_eq_pair265`, Sub299) and the bound only weakens
(`|M| ≤ |L|`).  At the stage-2 call site this covers the case
`|Y| ≤ |X|` by applying `hB1ss51_discharge269` at `(M,L) := (Y,X)`
— subject to the swapped η-fit, which needs a lower bound on
`|Y|/|X|` (equivalently on `|Bδ|/|C|`) not retained by
`stage1_strong269`'s statement. -/
theorem ss51Output264_swap269 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A M L : Finset G} {k : ℕ} {ε Dexp : ℝ}
    (hε : 0 ≤ ε) (hML : (M.card : ℝ) ≤ (L.card : ℝ))
    (h : Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (M := M) (L := L)
      k ε Dexp) :
    Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (M := L) (L := M)
      k ε Dexp := by
  classical
  obtain ⟨T, hTsub, hTne, hdens, huv⟩ := h
  refine ⟨T, hTsub, hTne, hdens, fun a b ha hb x => ?_⟩
  rw [← triple_eq_pair265 A M L (x + ∑ j, (b j - a j)),
    ← triple_eq_pair265 A M L x]
  refine le_trans (huv a b ha hb x) ?_
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hfrac : (M.card : ℝ) / (Fintype.card G : ℝ)
      ≤ (L.card : ℝ) / (Fintype.card G : ℝ) :=
    (div_le_div_iff_of_pos_right hGpos).mpr hML
  have hAfrac : (0 : ℝ) ≤ (A.card : ℝ) / (Fintype.card G : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hfrac hAfrac) hε

/-! ## §4. Combined discharge (KmInputs269 field shape + (Dbl) + (Eta)) -/

/-- **Combined `hB1ss51` discharge at the step269 call-site shape**:
the `KmInputs269.hB1ss51` field (`Sub322KmRecord2` lines 228-238:
`hRelG : RelPerStep269`, then `0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr →
0 < #Γ₀ → A,M,L nonempty → 0 ≤ ε → k ≤ Dpar+2 → 1/(Dpar+2) ≤ ε →
∃K ≤ 2^Dpar → 2^{-Dpar} ≤ |M|/|L| → ∃Dexp ≤ Css·(Dpar+2)^6 ∧
Ss51Output264`) with the two hypotheses Sub317 needs made
explicit: (Dbl) `∃K, 0<K ∧ 1≤K ∧ K≤2^Dpar ∧ |A+Bohr| ≤ K|A|`
(`Dbl269`/`dbl269_of_bohr_*269` above) and (Eta) `|M| ≤ |L|`
(`Eta269` above), at `Css = Css269 = 49152013`
(`Sub318Ss51Forall.Css269`).  The `hRelG` argument is dropped
(it is unused by the Sub317 route; cf. the header flag on
`RelTransfer264` vs `RelPerStep269`).  Proof: Sub318's proof of
`hB1ss51_of_ss51_unconditional` (lines 260-306) from its public
lemmas + `ss51_unconditional268`, verbatim except for the dropped
argument. -/
theorem hB1ss51_discharge269 :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
      {Γ₀ : Finset (AddChar G ℂ)} {ρ0 : ℝ} {A M L : Finset G} {k : ℕ}
      {ε : ℝ} {Dpar : ℕ},
      0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ₀ ρ0 → 0 < (Γ₀.card : ℝ) →
      A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
      (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
      (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
        ((sumset265 A (bohrSet Γ₀ ρ0)).card : ℝ) ≤ K * (A.card : ℝ)) →
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
      (M.card : ℝ) ≤ (L.card : ℝ) →
      ∃ Dexp : ℝ, Dexp ≤ Css269 * ((Dpar : ℝ) + 2) ^ 6 ∧
        Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ0) (A := A) (M := M) (L := L)
          k ε Dexp := by
  intro G _ _ _ Γ₀ ρ0 A M L k ε Dpar _hρ0pos _hρ2 _hreg _hdpos
    _hAne hMne hLne _hε0 hkle hεge hKex hηge hMleL
  obtain ⟨K, _hKpos, hK1, hKle, hdbl⟩ := hKex
  set D : ℝ := (Dpar : ℝ) + 2 with hDdef
  have hDge2 : (2 : ℝ) ≤ D := by
    rw [hDdef]
    have hnn : (0 : ℝ) ≤ (Dpar : ℝ) := Nat.cast_nonneg Dpar
    linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hM0 : (0 : ℝ) < (M.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hMne
  have hL0 : (0 : ℝ) < (L.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hLne
  have hηpos : (0 : ℝ) < (M.card : ℝ) / (L.card : ℝ) := div_pos hM0 hL0
  have hη1 : (M.card : ℝ) / (L.card : ℝ) ≤ 1 := by
    rw [div_le_one hL0]
    exact hMleL
  obtain ⟨hlogη0, hlogηle⟩ := log_two_div_bounds269 hηpos hη1 hηge
  obtain ⟨hlogK0, hlogKle⟩ := log_two_mul_bounds269 hK1 hKle
  set ε' : ℝ := min ε 1 with hε'def
  have hεpos : (0 : ℝ) < ε :=
    lt_of_lt_of_le (div_pos (by norm_num) hDpos) hεge
  have hε'pos : (0 : ℝ) < ε' := lt_min hεpos (by norm_num)
  have hε'le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'leε : ε' ≤ ε := min_le_left ε 1
  have hε'ge : (1 : ℝ) / D ≤ ε' := by
    by_cases hεle : ε ≤ 1
    · have hε'eq : ε' = ε := min_eq_left hεle
      rw [hε'eq]
      exact hεge
    · have hε'eq : ε' = 1 := min_eq_right (le_of_not_ge hεle)
      rw [hε'eq, div_le_one hDpos]
      linarith
  have hkD : (k : ℝ) ≤ D := hkle
  have hdexp := dexp_bound269 (D := D)
    (p := 3 * Real.log (2 / ((M.card : ℝ) / (L.card : ℝ))))
    (t := (k : ℝ) ^ 2) (u := Real.log (2 * K)) (e := ε')
    hDge2 (by linarith [hlogη0]) (by linarith [hlogηle])
    (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg k) hkD 2)
    hlogK0 hlogKle hε'pos hε'ge
  have hSS' := ss51_unconditional268 (Γ₀ := Γ₀) (ρ := ρ0) (A := A)
    (M := M) (L := L) (ε := ε') (K := K)
    (η := (M.card : ℝ) / (L.card : ℝ))
    (p := 3 * Real.log (2 / ((M.card : ℝ) / (L.card : ℝ))))
    _hρ0pos.le hε'pos hε'le1 hMne hLne rfl rfl hMleL hK1 hdbl (kk := k)
  have hSS := ss51Output264_mono_eps269 hε'leε hSS'
  exact ⟨_, hdexp, hSS⟩

/-! ## §5. Call-site instantiations (step269 / stage3) -/

/-- **Stage-3 call-site discharge** (`A := A2`, `(M,L) := (Mm,Ll)`,
`Dpar := ⌈d0⌉₊+1`): the B3-field density
`(2:ℝ)^{-(d0+1)} ≤ |A2|/|G|` (`Sub322KmRecord2` lines 306-307)
supplies (Dbl) via `Dbl269` at `Dpar = ⌈d0⌉₊+1`; (Eta) `|Mm| ≤ |Ll|`
and the η-fit at this `Dpar` are explicit hypotheses (the latter
is proved from stage-2 data in `stage3_call_discharge269_stage2`).
Conclusion: `∃ Dexp ≤ Css269·(Dpar+2)^6 ∧ Ss51Output264
(Γ₀,ρ0,A2,Mm,Ll) k ε Dexp` — exactly what the `hSS51` call in
`stage3_prog267` (Sub312 lines 1077-1079) / `stage3_core268`
(Sub316 lines 922-924) consumes, except at the enlarged
`Dpar = ⌈d0⌉₊+1` (see `rank_allowance269_bigDpar` for the
`Dpar ≤ d0+2` budget reconciliation). -/
theorem stage3_call_discharge269 {Gp : Type} [AddCommGroup Gp] [Fintype Gp]
    [DecidableEq Gp] {Γ₀ : Finset (AddChar Gp ℂ)} {ρ0 : ℝ}
    {A2 Mm Ll : Finset Gp} {k : ℕ} {ε d0 : ℝ}
    (hd0 : 0 ≤ d0) (hρ0pos : 0 < ρ0) (hρ2 : ρ0 ≤ 2)
    (hreg : IsRegularBohr Γ₀ ρ0) (hdpos : 0 < (Γ₀.card : ℝ))
    (hA2 : A2.Nonempty) (hMm : Mm.Nonempty) (hLl : Ll.Nonempty)
    (hε0 : 0 ≤ ε)
    (hkle : (k : ℝ) ≤ ((Nat.ceil d0 + 1 : ℕ) : ℝ) + 2)
    (hεge : (1 : ℝ) / (((Nat.ceil d0 + 1 : ℕ) : ℝ) + 2) ≤ ε)
    (hdensA2 : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / (Fintype.card Gp : ℝ))
    (hEta : (Mm.card : ℝ) ≤ (Ll.card : ℝ))
    (hηfit : (1 : ℝ) / (2 : ℝ) ^ (Nat.ceil d0 + 1)
      ≤ (Mm.card : ℝ) / (Ll.card : ℝ)) :
    ∃ Dexp : ℝ, Dexp ≤ Css269 * (((Nat.ceil d0 + 1 : ℕ) : ℝ) + 2) ^ 6 ∧
      Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ0) (A := A2) (M := Mm) (L := Ll)
        k ε Dexp := by
  have hDpar : d0 + 1 ≤ ((Nat.ceil d0 + 1 : ℕ) : ℝ) :=
    (ceil_add_one_bounds269 hd0).1
  have hDbl := Dbl269 (A := A2) (B := bohrSet Γ₀ ρ0) (Dpar := Nat.ceil d0 + 1)
    hd0 hA2 hdensA2 hDpar
  exact hB1ss51_discharge269 hρ0pos hρ2 hreg hdpos hA2 hMm hLl hε0
    hkle hεge hDbl hηfit hEta

/-- **Stage-3 call-site discharge, stage-2 form**: `(Mm,Ll) := (X,Y)`
from `Stage2Pair269 A2 ε0 Bδ C X Y d k'` with `|Bδ| ≤ |C|`
(stage-1, `stage1_strong269`) and fit `2d·k'+1 ≤ ⌊d0⌋₊`; the
η-fit at `Dpar = ⌈d0⌉₊+1` is proved internally
(`eta269_fit_at_bigDpar269`), (Dbl) comes from the B3-field
density on `A2`, and (Eta) `|X| ≤ |Y|` is taken as an explicit
hypothesis — it does *not* follow from `Stage2Pair269` +
`|Bδ| ≤ |C|` (see `eta269_stage2pair269`).  This is the exact
`(A,M,L)` instantiation consumed at the `hSS51` call inside
`stage3_prog267`/`stage3_core268` when fed by `step269`'s
`h.hB1ss51 hRelG` argument (`Sub322KmRecord2` line 929). -/
theorem stage3_call_discharge269_stage2 {Gp : Type} [AddCommGroup Gp]
    [Fintype Gp] [DecidableEq Gp] {Γ₀ : Finset (AddChar Gp ℂ)}
    {ρ0 ε0 d0 d : ℝ} {A2 Bδ C X Y : Finset Gp} {k' k : ℕ} {ε : ℝ}
    (hd0 : 0 ≤ d0) (hρ0pos : 0 < ρ0) (hρ2 : ρ0 ≤ 2)
    (hreg : IsRegularBohr Γ₀ ρ0) (hdpos : 0 < (Γ₀.card : ℝ))
    (hA2 : A2.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hε0 : 0 ≤ ε)
    (hkle : (k : ℝ) ≤ ((Nat.ceil d0 + 1 : ℕ) : ℝ) + 2)
    (hεge : (1 : ℝ) / (((Nat.ceil d0 + 1 : ℕ) : ℝ) + 2) ≤ ε)
    (hdensA2 : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / (Fintype.card Gp : ℝ))
    (hpair : Stage2Pair269 A2 ε0 Bδ C X Y d k')
    (hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ))
    (hfit : 2 * d * (k' : ℝ) + 1 ≤ (Nat.floor d0 : ℝ))
    (hEtaXY : (X.card : ℝ) ≤ (Y.card : ℝ)) :
    ∃ Dexp : ℝ, Dexp ≤ Css269 * (((Nat.ceil d0 + 1 : ℕ) : ℝ) + 2) ^ 6 ∧
      Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ0) (A := A2) (M := X) (L := Y)
        k ε Dexp := by
  have hηfit := eta269_fit_at_bigDpar269 hd0 hpair hBC hfit
  exact stage3_call_discharge269 hd0 hρ0pos hρ2 hreg hdpos hA2 hX hY
    hε0 hkle hεge hdensA2 hEtaXY hηfit

/-! ## §6. Budget reconciliation at `Dpar = ⌈d0⌉₊+1 ≤ d0+2` -/

/-- **Rank allowance at the enlarged `Dpar`** (`(Dpar:ℝ) ≤ d0+2`
instead of Sub312 `rankBudget267` / Sub318 `rank_allowance269`'s
`(Dpar:ℝ) ≤ d0`): with `Css ≥ 0` and `512·Css+16 ≤ K63`,
`4·(2·Css·(Dpar+2)^6 + 4 log 2) + 1 ≤ K63·(d0+2)^8`.
Proof: `(Dpar+2)^6 ≤ (d0+4)^6 ≤ 64·(d0+2)^8`, and the factor
`64` is absorbed by the `8·64 = 512` slack in `K63 ≥ 512·Css+16`
exactly as in Sub318 `rank_allowance269`.  Hence `Css269` needs
no recomputation: the same constant and the same `K63` condition
work at `Dpar = ⌈d0⌉₊+1`; only the hypothesis `(Dpar:ℝ) ≤ d0`
of `rankBudget267`/`rank_allowance269` must be relaxed to
`≤ d0+2` (and used here) when `stage3_prog267`/`stage3_core268`
are fed at this `Dpar`. -/
theorem rank_allowance269_bigDpar {Css : ℝ} {K63n : ℕ} {d0 : ℝ}
    {Dpar : ℕ}
    (hCss : 0 ≤ Css) (hK63ge : 512 * Css + 16 ≤ (K63n : ℝ))
    (hd0 : 0 ≤ d0) (hDpar : (Dpar : ℝ) ≤ d0 + 2) :
    4 * (2 * Css * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2) + 1
      ≤ (K63n : ℝ) * (d0 + 2) ^ 8 := by
  have hD2 : (2 : ℝ) ≤ d0 + 2 := by linarith
  have hpow1 : ((Dpar : ℝ) + 2) ^ 6 ≤ (d0 + 4) ^ 6 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) Dpar]
  have h64 : (d0 + 4) ^ 6 ≤ 64 * (d0 + 2) ^ 8 := by
    have hle : d0 + 4 ≤ 2 * (d0 + 2) := by linarith
    have h1 : (d0 + 4) ^ 6 ≤ (2 * (d0 + 2)) ^ 6 :=
      pow_le_pow_left₀ (by linarith) hle 6
    have h2 : (2 * (d0 + 2)) ^ 6 = 64 * (d0 + 2) ^ 6 := by
      rw [mul_pow]
      norm_num
    have h3 : (d0 + 2) ^ 6 ≤ (d0 + 2) ^ 8 :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ d0 + 2) (by norm_num)
    linarith [h1, h2.le, h3]
  have hpowle : ((Dpar : ℝ) + 2) ^ 6 ≤ 64 * (d0 + 2) ^ 8 :=
    le_trans hpow1 h64
  have hXnn : (0 : ℝ) ≤ (d0 + 2) ^ 8 := by positivity
  have hXge : (256 : ℝ) ≤ (d0 + 2) ^ 8 := by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ (d0 + 2) ^ 8 := pow_le_pow_left₀ (by norm_num) hD2 8
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one269
  have ha1 : Css * ((Dpar : ℝ) + 2) ^ 6 ≤ 64 * (Css * (d0 + 2) ^ 8) := by
    have h := mul_le_mul_of_nonneg_left hpowle hCss
    calc Css * ((Dpar : ℝ) + 2) ^ 6 ≤ Css * (64 * (d0 + 2) ^ 8) := h
      _ = 64 * (Css * (d0 + 2) ^ 8) := by ring
  have ha2 : (512 * Css + 16) * (d0 + 2) ^ 8 ≤ (K63n : ℝ) * (d0 + 2) ^ 8 :=
    mul_le_mul_of_nonneg_right hK63ge hXnn
  have ha3 : (16 : ℝ) * Real.log 2 + 1 ≤ 16 * (d0 + 2) ^ 8 := by
    linarith [hXge, hlog2]
  have ha4 : (512 : ℝ) * Css * (d0 + 2) ^ 8 ≤ (K63n : ℝ) * (d0 + 2) ^ 8 := by
    have h16nn : (0 : ℝ) ≤ 16 * (d0 + 2) ^ 8 := by positivity
    linarith [ha2, h16nn]
  have hCssXnn : (0 : ℝ) ≤ Css * (d0 + 2) ^ 8 := mul_nonneg hCss hXnn
  have ha5 : 8 * (Css * ((Dpar : ℝ) + 2) ^ 6)
      ≤ 512 * (Css * (d0 + 2) ^ 8) := by
    have h8 := mul_le_mul_of_nonneg_left ha1 (show (0 : ℝ) ≤ 8 by norm_num)
    linarith [h8, hCssXnn]
  linarith [ha5, ha4, ha3]

end Erdos787Analytic.Sub326DblEta

#print axioms Erdos787Analytic.Sub326DblEta.Dbl269
#print axioms Erdos787Analytic.Sub326DblEta.dbl269_of_bohr_cover269
#print axioms Erdos787Analytic.Sub326DblEta.dbl269_of_bohr_factor_two269
#print axioms Erdos787Analytic.Sub326DblEta.Eta269
#print axioms Erdos787Analytic.Sub326DblEta.eta269_stage2pair269
#print axioms Erdos787Analytic.Sub326DblEta.eta269_fit_at_bigDpar269
#print axioms Erdos787Analytic.Sub326DblEta.ss51Output264_swap269
#print axioms Erdos787Analytic.Sub326DblEta.hB1ss51_discharge269
#print axioms Erdos787Analytic.Sub326DblEta.stage3_call_discharge269
#print axioms Erdos787Analytic.Sub326DblEta.stage3_call_discharge269_stage2
#print axioms Erdos787Analytic.Sub326DblEta.rank_allowance269_bigDpar
