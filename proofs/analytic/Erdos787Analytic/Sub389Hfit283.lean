import Erdos787Analytic.Sub385Capstone10
import Erdos787Analytic.Sub384Hfit
import Erdos787Analytic.Sub372RankCap
import Erdos787Analytic.Sub356HlogInv
import Erdos787Analytic.Sub355DblEta2
import Erdos787Analytic.Sub326DblEta

/-!
# Sub284: discharge of `hfit283` + `hpof283` (Sub385 `KmInputs280` fields)

Scratch only: `C:\Temp\opencode\sub284_hfit283.lean` (+ report
`C:\Temp\opencode\sub284_hfit283.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub284_hfit283.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub389Hfit283`.

Verbatim fields (Sub385Capstone10 §6):
* `DblEtaFit283` (hfit283): at a preserved witness `hh` with the
  field exponent hypotheses `hexp0/hexp`
  (`2·hh.d·hh.k'+1+#Γ·logb₂(10/(ηρ)) ≤ 522(d0+2)²`), existence of
  `Dpar, K` with the `525^4` budget, `1≤K≤2^Dpar`, X-doubling
  against `bohrSet Γ ρ`, `|Y|≤|negSublevel269 A2 (1/16)|`, and the
  global η-fit `2^{-Dpar}≤|Y|/|negSublevel|`.
* `DblEtaPof283` (hpof283): the same hypotheses plus, for every
  `Dpar, K` satisfying those six fit conjuncts, the ∀`Δ` progression
  clause at `K63_278, C10_278, Cd2_278, Cr_278`.

Verdicts (see report for the full per-clause audit):
* `hfit283_discharge284`: proved modulo exactly the Eta-smallness
  input `|Bδ|≤|G|/17` at the preserved witness (→ `|Y|≤|−F|` by
  Sub355 `eta_le_of_Bsmall276`). Budget/η-fit are Sub371 at
  `DparNat`; X-doubling is Sub326 `Dbl269` fed by Sub355
  `X_density_of_stage2_276` at `aB=#Γ·logb₂(10/(ηρ))` — no
  transport/`k_in`/`n≤257`/`aB`/window/`hFloc` input is needed on
  this route, because the field already hypothesises the global
  exponent bound. The Sub384 local route (transport
  `hh.k≤22·k_in`, `hh.n≤257`, `aB≤2`, window, `hFloc`) proves only
  the *local* exponent/budget/η-fit (`hfit283_local_of_transport284`
  below) and cannot yield the global log term
  (`global_hfit_not_from_dk284`, Sub384 countermodel).
* `hpof283_discharge284`: proved modulo exactly `30≤d0`,
  `logb₂(1/ρ)≤(d0+2)²`, `logb₂(#Γ)≤(d0+2)²`,
  `∀Δ,ρ' logb₂(2π(#(Γ∪Δ)+1))≤(d0+2)²`, the ∀`Δ,ρ'` uniform floor
  and the ∀`Δ,ρ'` h85 rank clause (Sub384 `hpof279_discharge283`
  at the Sub385 constants). The `logb₂(#Γ)` and `logb₂(2πR)`
  inputs are discharged in `hpof283_pointwise_of_bounds284` from
  `#Γ≤Rmax272 K63_278 (d0+2)` and `Lb272 K63_278+4≤d0+2`;
  `logb₂(1/ρ)` is discharged in `rhoLog_le_of_sandwich284` from a
  sandwich-Ex73 lower bound `πδ/6≤ρ`, `δ=(1/512)/(2rn)`,
  `rn≤Rmax272`, `Lb272+11≤d0+2` (site mismatch flagged in the
  report: `step277` uses the exact Sub349 Ex73 form, not the
  sandwich form).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub320M1a
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub371Stage2Preserved
open Erdos787Analytic.Sub372RankCap
open Erdos787Analytic.Sub385Capstone10

namespace Erdos787Analytic.Sub389Hfit283

/-! ## §0. Audit lemmas: `n` lower bound, global-log countermodel, `Cstep265 ≥ 1` -/

/-- **Preserved `n` is at least 257, not at most**: `hh.hn_lt` at
`ε0 = 1/4` is `((2:ℝ)^(-(1/32)))^hh.n < 1/256`, so `257 ≤ hh.n`
(Sub344 `ge_257_of_pow_lt274`, Sub371 argument) and `257 ≤ hh.k'`.
No field of `Stage2Preserved279` gives `hh.n ≤ 257` (no minimality
is retained), and `hh.k` is unconstrained above (`hk : 1 ≤ k` only);
the transport bound `hh.k ≤ 22·k_in` is available only at the
`step277` site from the (there discarded) `prop89` output. -/
theorem preserved_n_ge_257284 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A X Y : Finset G}
    (hh : Stage2Preserved279 A (1 / 4) X Y) :
    257 ≤ hh.n ∧ 257 ≤ hh.k' := by
  have hn1 : (((2 : ℝ) ^ (-(1 / 32 : ℝ))) ^ hh.n) < 1 / 256 := by
    have h1 : (((1 / 4 : ℝ) / 4) / 2) = 1 / 32 := by norm_num
    have h2 : (((1 / 4 : ℝ) / 4) / 16) = 1 / 256 := by norm_num
    have hnn := hh.hn_lt
    rw [h1, h2] at hnn
    exact hnn
  have hn257 : 257 ≤ hh.n :=
    Erdos787Analytic.Sub344EtaFit.ge_257_of_pow_lt274 hn1
  refine ⟨hn257, ?_⟩
  rw [hh.hk'_eq]
  exact le_trans hn257 (le_max_right _ _)

/-- **Global-log exponent does not follow from `d,k'` bounds**
(Sub384 `global_hfit_not_from_dk283` verbatim): hence the Sub384
local exponent bound cannot discharge the field's global `hexp`;
`hexp` remains a hypothesis of `DblEtaFit283` itself. -/
theorem global_hfit_not_from_dk284 :
    ∃ d0 d : ℝ, ∃ k' : ℕ, ∃ Γc t : ℝ,
      0 ≤ d0 ∧ 0 ≤ d ∧ d ≤ d0 + 1 ∧ (k' : ℝ) ≤ 132 * (d0 + 2)
      ∧ 0 < t ∧ t ≤ 2
      ∧ ¬ (2 * d * (k' : ℝ) + 1 + 2 * (Γc * Real.logb 2 (10 / t))
          ≤ 522 * (d0 + 2) ^ 2) :=
  Erdos787Analytic.Sub384Hfit.global_hfit_not_from_dk283

/-- `1 ≤ Cstep265 = log 2 / log (1+1/1024)` (denominator `≤ log 2`). -/
theorem Cstep265_ge_one284 : (1 : ℝ) ≤ Cstep265 := by
  unfold Cstep265
  rw [one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 1 + 1 / 1024))]
  exact Real.log_le_log (by norm_num) (by norm_num)

/-! ## §1. `hfit283`: pointwise core and field form -/

/-- **Pointwise `hfit283` core**: at one preserved witness `hh`
(field hypotheses verbatim, including the global exponent bound
`hexp0/hexp`), modulo exactly the Eta-smallness input
`hBsmall : |hh.Bδ| ≤ |G|/17`, the six `DblEtaFit283` fit conjuncts
hold at `Dpar = hh.DparNat`:
* budget: Sub371 `DparNat_pow4_le_preserved279` from `hexp`;
* η-fit: Sub371 `eta_fit_preserved279`;
* doubling: Sub326 `Dbl269` (density route, `K = 2^DparNat`) fed by
  Sub355 `X_density_of_stage2_276` at `aB = #Γ·logb₂(10/(ηρ))`
  (`exists_density_exponent_bohr276` at `t = ηρ`, `|Bδ|≤|C|` is
  `hh.hBC`); `DparNat = ⌈2dk'+aB+1⌉₊` is exactly the `Dbl269`
  requirement `(2dk'+aB)+1 ≤ Dpar`;
* Eta `|Y|≤|−F|`: Sub355 `eta_le_of_Bsmall276` from `hBsmall`. -/
theorem hfit283_pointwise284 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {ρ d0 : ℝ}
    {A2 X Y : Finset G}
    (hA2 : A2.Nonempty)
    (hdens : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / (Fintype.card G : ℝ)) (hd0 : 0 ≤ d0)
    (hh : Stage2Preserved279 A2 (1 / 4) X Y)
    (hΓeq : hh.Γ = Γ) (hρeq : hh.ρ = ρ) (hηpos : 0 < hh.η)
    (hηρ2 : hh.η * ρ ≤ 2) (hρpos : 0 < ρ)
    (hexp0 : 0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)))
    (hexp : 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
      ≤ 522 * (d0 + 2) ^ 2)
    (hBsmall : (hh.Bδ.card : ℝ) ≤ (Fintype.card G : ℝ) / 17) :
    ∃ (Dpar : ℕ) (K : ℝ),
      ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
      1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
      ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
      (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
        (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
  classical
  -- Field exponent hypotheses in `hh` form (rewrite `ρ` to `hh.ρ`).
  rw [← hρeq] at hexp0 hexp
  have hρposhh : 0 < hh.ρ := by rw [hρeq]; exact hρpos
  have hηρ2hh : hh.η * hh.ρ ≤ 2 := by rw [hρeq]; exact hηρ2
  -- Budget and global η-fit at `DparNat` (Sub371).
  have hpow4 : ((hh.DparNat : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 :=
    DparNat_pow4_le_preserved279 hh hd0 hexp0 hexp
  have hηfit : (1 : ℝ) / (2 : ℝ) ^ hh.DparNat
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
    eta_fit_preserved279 hA2 hh hρposhh hηpos hηρ2hh
  -- Bohr density exponent at `t = ηρ` for `Bδ` (Sub355).
  have htpos : (0 : ℝ) < hh.η * hh.ρ := mul_pos hηpos hρposhh
  obtain ⟨aB, haBnn, haBeq, hdensB0⟩ :=
    Erdos787Analytic.Sub355DblEta2.exists_density_exponent_bohr276
      (Γ := hh.Γ) (t := hh.η * hh.ρ) htpos hηρ2hh
  have hdensB : (2 : ℝ) ^ (-aB)
      ≤ (hh.Bδ.card : ℝ) / (Fintype.card G : ℝ) := by
    rw [hh.hBδ_eq]
    exact hdensB0
  -- X-density (Sub355) and `0 ≤ d` (Sub384 `d_bounds283`).
  have hXdens : (2 : ℝ) ^ (-(2 * hh.d * (hh.k' : ℝ) + 1 + aB))
      ≤ (X.card : ℝ) / (Fintype.card G : ℝ) :=
    Erdos787Analytic.Sub355DblEta2.X_density_of_stage2_276
      hh.hpair hh.hBC hdensB
  have hdnn : 0 ≤ hh.d :=
    (Erdos787Analytic.Sub384Hfit.d_bounds283 hA2 hh hd0 hdens).1
  have hd0dbl : (0 : ℝ) ≤ 2 * hh.d * (hh.k' : ℝ) + aB := by
    have h1 : (0 : ℝ) ≤ 2 * hh.d * (hh.k' : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hdnn) (Nat.cast_nonneg _)
    linarith
  have hdensX' : (2 : ℝ) ^ (-((2 * hh.d * (hh.k' : ℝ) + aB) + 1))
      ≤ (X.card : ℝ) / (Fintype.card G : ℝ) := by
    have e : -((2 * hh.d * (hh.k' : ℝ) + aB) + 1)
        = -(2 * hh.d * (hh.k' : ℝ) + 1 + aB) := by ring
    rw [e]
    exact hXdens
  have hDparge : (2 * hh.d * (hh.k' : ℝ) + aB) + 1
      ≤ (hh.DparNat : ℝ) := by
    have hDp : ((hh.DparNat : ℕ) : ℝ)
        = ((Nat.ceil (2 * hh.d * (hh.k' : ℝ)
            + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * hh.ρ)) + 1) : ℕ) : ℝ) :=
      rfl
    rw [hDp, haBeq]
    have h := Nat.le_ceil (2 * hh.d * (hh.k' : ℝ)
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * hh.ρ)) + 1)
    linarith [h]
  have hXne : X.Nonempty := hh.hpair.2.2.1
  obtain ⟨K, _hKpos, hK1, hKle, hdbl⟩ :=
    Erdos787Analytic.Sub326DblEta.Dbl269 (A := X) (B := bohrSet Γ ρ)
      (d0 := 2 * hh.d * (hh.k' : ℝ) + aB) (Dpar := hh.DparNat)
      hd0dbl hXne hdensX' hDparge
  -- Eta from the smallness input (Sub355).
  have hEta : (Y.card : ℝ)
      ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
    Erdos787Analytic.Sub355DblEta2.eta_le_of_Bsmall276 hA2 hh.hpair hBsmall
  exact ⟨hh.DparNat, K, hpow4, hK1, hKle, hdbl, hEta, hηfit⟩

/-- **`hfit283_discharge284`** — the Sub385 field `DblEtaFit283`
verbatim, modulo exactly the Eta-smallness input
`hBsmall_all : ∀ hh (at `Γ,ρ`), |hh.Bδ| ≤ |G|/17`. (No `|Bδ|≤|G|/17`
is entailed by `Stage2Preserved279`: Sub355
`bohr_card_div17_counterexample276`.) -/
theorem hfit283_discharge284
    (hBsmall_all : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {X Y : Finset (∀ i, ZMod (Ns' i))}
      (hh : Stage2Preserved279 A2 (1 / 4) X Y),
      hh.Γ = Γ → hh.ρ = ρ →
      (hh.Bδ.card : ℝ)
        ≤ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) / 17) :
    DblEtaFit283 := by
  intro r' Ns' instNs' Γ ρ A2 d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdens hd0 X Y hh hΓeq hρeq hηpos hηρ2 hexp0 hexp
  haveI : ∀ i, NeZero (Ns' i) := instNs'
  exact hfit283_pointwise284 hA2ne hdens hd0 hh hΓeq hρeq hηpos hηρ2
    hρpos hexp0 hexp (hBsmall_all hh hΓeq hρeq)

/-- **Sub384 local route, for audit** (not the field form): under
the retained transport `hh.k ≤ 22·k_in` with
`k_in = 4(⌈d0+1⌉₊+1)`, `hh.n ≤ 257`, `aB ≤ 2`, the Sub372 window
bound `hW` and local nonemptiness `hFloc`, Sub384
`hfit279_discharge283` gives the *local* exponent bound, the
`^4` budget at `⌈2dk'+1⌉₊+aB`, and the *local* η-fit
`2^{-Dpar} ≤ |X|/|L_loc|` — different objects from the field's
global `|Y|/|negSublevel|` conjuncts, and none of
`k_in`-transport/`n≤257`/`aB`/`hW`/`hFloc` is a field of
`Stage2Preserved279` (see `preserved_n_ge_257284`). -/
theorem hfit283_local_of_transport284 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A2 X Y : Finset G} {d0 : ℝ} {k_in aB : ℕ}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y)
    (hA2 : A2.Nonempty) (hd0 : 0 ≤ d0)
    (hdens : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / (Fintype.card G : ℝ))
    (hkin : k_in = 4 * (Nat.ceil (d0 + 1) + 1))
    (hkbound : (hh.k : ℝ) ≤ 22 * (k_in : ℝ))
    (hnle : hh.n ≤ 257) (haB : aB ≤ 2)
    (hW : ((locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ))).card : ℝ)
      ≤ (2 : ℝ) ^ aB * (hh.C.card : ℝ))
    (hFloc : (locFloc279 A2 (1 / 16)
      (locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ)))).Nonempty) :
    2 * hh.d * (hh.k' : ℝ) + 1 ≤ 522 * (d0 + 2) ^ 2
    ∧ (((Nat.ceil (2 * hh.d * (hh.k' : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8
    ∧ (1 : ℝ) / (2 : ℝ) ^ (Nat.ceil (2 * hh.d * (hh.k' : ℝ) + 1) + aB)
      ≤ (X.card : ℝ)
        / ((locL279 A2 (1 / 16)
            (locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ)))).card : ℝ) :=
  Erdos787Analytic.Sub384Hfit.hfit279_discharge283 hh hA2 hd0 hdens
    hkin hkbound hnle haB hW hFloc

/-! ## §2. Log arithmetic: `logb₂(#Γ)`, `logb₂(2πR)`, `logb₂(1/ρ)` -/

/-- **`logb₂(#Γ) ≤ (d0+2)²` from a rank bound + `Lb272` threshold**:
`#Γ ≤ Rmax272 K63 (d0+2)` and `Lb272 K63 ≤ d0+2` (Sub335
`logb2_Rmax272_le`). -/
theorem logb_card_le284 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {K63 : ℕ} {d0 : ℝ} {Γ : Finset (AddChar G ℂ)}
    (hd0 : 0 ≤ d0) (hΓpos : 0 < (Γ.card : ℝ))
    (hΓbound : (Γ.card : ℝ) ≤ Rmax272 K63 (d0 + 2))
    (hLb : Lb272 K63 ≤ d0 + 2) :
    Real.logb 2 (Γ.card : ℝ) ≤ (d0 + 2) ^ 2 := by
  have hX1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have h1 : Real.logb 2 (Γ.card : ℝ)
      ≤ Real.logb 2 (Rmax272 K63 (d0 + 2)) :=
    Real.logb_le_logb_of_le (by norm_num) hΓpos hΓbound
  have h2 := logb2_Rmax272_le K63 hX1
  have h3 : Lb272 K63 * (d0 + 2) ≤ (d0 + 2) ^ 2 := by
    calc Lb272 K63 * (d0 + 2) ≤ (d0 + 2) * (d0 + 2) :=
          mul_le_mul_of_nonneg_right hLb (by linarith)
      _ = (d0 + 2) ^ 2 := by ring
  linarith [h1, h2, h3]

/-- **`logb₂(2π(#(Γ∪Δ)+1)) ≤ (d0+2)²` from the rank bound**: with
`#(Γ∪Δ)+1 ≤ #Γ + K63·(d0+2)⁸` (the `hpof278` rank form), `#Γ ≤
Rmax272 K63 (d0+2)`, `Lb272 K63 + 4 ≤ d0+2`: the rank term is
`≤ 2·Rmax272` (`K63·X⁸ ≤ Rmax` since `Cstep265 ≥ 1`, `X ≥ 1`), so
`logb₂(2πR) ≤ logb₂(2π) + 1 + logb₂(Rmax) ≤ 4 + Lb272·X ≤ X²`. -/
theorem logb_rank_le284 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {K63 : ℕ} {d0 : ℝ}
    {Γ Δ : Finset (AddChar G ℂ)}
    (hd0 : 0 ≤ d0) (hLb : Lb272 K63 + 4 ≤ d0 + 2)
    (hΓbound : (Γ.card : ℝ) ≤ Rmax272 K63 (d0 + 2))
    (hrank : ((Γ ∪ Δ).card : ℝ) + 1
      ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8) :
    Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
      ≤ (d0 + 2) ^ 2 := by
  set X : ℝ := d0 + 2 with hXdef
  have hX1 : (1 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hRmax1 : (1 : ℝ) ≤ Rmax272 K63 X := Rmax272_ge_one K63 hX1
  have hRmaxpos : (0 : ℝ) < Rmax272 K63 X :=
    lt_of_lt_of_le (by norm_num) hRmax1
  have hKleA : (K63 : ℝ) ≤ 1 + Cstep265 * (K63 : ℝ) := by
    have h1 : (K63 : ℝ) ≤ Cstep265 * (K63 : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) Cstep265_ge_one284
    linarith
  have hKleRmax : (K63 : ℝ) * X ^ 8 ≤ Rmax272 K63 X := by
    calc (K63 : ℝ) * X ^ 8 ≤ (K63 : ℝ) * X ^ 9 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hX1 (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ Rmax272 K63 X := by
          unfold Rmax272 Acoef272
          exact mul_le_mul_of_nonneg_right hKleA
            (pow_nonneg (by linarith) 9)
  have hRr : (((Γ ∪ Δ).card + 1 : ℕ) : ℝ)
      = ((Γ ∪ Δ).card : ℝ) + 1 := by push_cast; ring
  have hRle : (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) ≤ 2 * Rmax272 K63 X := by
    rw [hRr]
    linarith [hrank, hΓbound, hKleRmax]
  have hRpos : (0 : ℝ) < (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) := by positivity
  have hmono : Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
      ≤ Real.logb 2 (2 * Real.pi * (2 * Rmax272 K63 X)) :=
    Real.logb_le_logb_of_le (by norm_num)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) hRpos)
      (mul_le_mul_of_nonneg_left hRle (by positivity))
  have hsplit1 : Real.logb 2 (2 * Real.pi * (2 * Rmax272 K63 X))
      = Real.logb 2 (2 * Real.pi) + Real.logb 2 (2 * Rmax272 K63 X) :=
    Real.logb_mul (mul_ne_zero (by norm_num) Real.pi_pos.ne')
      (mul_ne_zero (by norm_num) hRmaxpos.ne')
  have hsplit2 : Real.logb 2 (2 * Rmax272 K63 X)
      = 1 + Real.logb 2 (Rmax272 K63 X) := by
    rw [Real.logb_mul (by norm_num) hRmaxpos.ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have h2pi : Real.logb 2 (2 * Real.pi) ≤ 3 :=
    Erdos787Analytic.Sub356HlogInv.logb2_twoPi_le3_277
  have hlogRmax : Real.logb 2 (Rmax272 K63 X) ≤ Lb272 K63 * X :=
    logb2_Rmax272_le K63 hX1
  have hLX : Lb272 K63 * X + 4 ≤ X ^ 2 := by
    calc Lb272 K63 * X + 4 ≤ Lb272 K63 * X + 4 * X := by linarith [hX1]
      _ = (Lb272 K63 + 4) * X := by ring
      _ ≤ X * X := mul_le_mul_of_nonneg_right hLb (by linarith)
      _ = X ^ 2 := by ring
  calc Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
      ≤ Real.logb 2 (2 * Real.pi * (2 * Rmax272 K63 X)) := hmono
    _ = Real.logb 2 (2 * Real.pi) + (1 + Real.logb 2 (Rmax272 K63 X)) := by
        rw [hsplit1, hsplit2]
    _ ≤ 3 + (1 + Lb272 K63 * X) := by linarith [h2pi, hlogRmax]
    _ ≤ X ^ 2 := by linarith [hLX]

/-- **`logb₂(1/ρ) ≤ (d0+2)²` from a sandwich-Ex73 lower bound**:
`πδ/6 ≤ ρ` with `δ = (1/512)/(2·rn) = 1/(1024·rn)`, `rn ≤
Rmax272 K63 (d0+2)`, `Lb272 K63 + 11 ≤ d0+2`. Then
`1/ρ ≤ 6/(πδ) ≤ 2048·rn` (`π ≥ 3`), so
`logb₂(1/ρ) ≤ 11 + logb₂(rn) ≤ 11 + Lb272·X ≤ X²`.
NOTE (site mismatch): this is the Sub301 sandwich form
(`exists_regular_bohr_sandwich265` / Sub385
`hEx73_sandwich270_proved`); the `step277` site uses the exact
Sub349 form `hEx73_273_discharge_full275`, which carries no
`πδ/6` lower bound — see report. -/
theorem rhoLog_le_of_sandwich284 {δ ρ rn d0 : ℝ} {K63 : ℕ}
    (hd0 : 0 ≤ d0) (hδpos : 0 < δ) (hrnpos : 0 < rn)
    (hρge : Real.pi * δ / 6 ≤ ρ) (hδeq : δ = (1 / 512) / (2 * rn))
    (hrnbound : rn ≤ Rmax272 K63 (d0 + 2))
    (hLb : Lb272 K63 + 11 ≤ d0 + 2) :
    Real.logb 2 (1 / ρ) ≤ (d0 + 2) ^ 2 := by
  have hX1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hρpos : (0 : ℝ) < ρ :=
    lt_of_lt_of_le (by positivity) hρge
  have hle1 : (1 : ℝ) / ρ ≤ 2048 * rn := by
    have step1 : (1 : ℝ) / ρ ≤ 6 / (Real.pi * δ) := by
      have h := one_div_le_one_div_of_le
        (show (0 : ℝ) < Real.pi * δ / 6 by positivity) hρge
      rwa [one_div_div] at h
    have step2 : 6 / (Real.pi * δ) ≤ 2048 * rn := by
      rw [hδeq]
      have heq : 6 / (Real.pi * ((1 / 512) / (2 * rn)))
          = 6144 * rn / Real.pi := by
        field_simp
        ring
      rw [heq, div_le_iff₀ Real.pi_pos]
      have hmul : 3 * rn ≤ Real.pi * rn :=
        mul_le_mul_of_nonneg_right Real.pi_gt_three.le hrnpos.le
      nlinarith [hmul]
    exact le_trans step1 step2
  have hlog1 : Real.logb 2 (1 / ρ) ≤ 11 + Real.logb 2 rn := by
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < 1 / ρ) hle1
    have hsplit : Real.logb 2 (2048 * rn) = 11 + Real.logb 2 rn := by
      rw [Real.logb_mul (by norm_num) hrnpos.ne']
      have e : (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
      rw [e, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    rwa [hsplit] at hmono
  have hlogr : Real.logb 2 rn ≤ Lb272 K63 * (d0 + 2) :=
    le_trans (Real.logb_le_logb_of_le (by norm_num) hrnpos hrnbound)
      (logb2_Rmax272_le K63 hX1)
  have hLX : Lb272 K63 * (d0 + 2) + 11 ≤ (d0 + 2) ^ 2 := by
    calc Lb272 K63 * (d0 + 2) + 11
        ≤ Lb272 K63 * (d0 + 2) + 11 * (d0 + 2) := by linarith [hX1]
      _ = (Lb272 K63 + 11) * (d0 + 2) := by ring
      _ ≤ (d0 + 2) * (d0 + 2) :=
          mul_le_mul_of_nonneg_right hLb (by linarith)
      _ = (d0 + 2) ^ 2 := by ring
  linarith [hlog1, hlogr, hLX]

/-! ## §3. `hpof283`: pointwise cores and field form -/

/-- **Pointwise `hpof283` core**: the `DblEtaPof283` conclusion at
one instance (`Dpar, K` satisfying the fit conjuncts), modulo
exactly: `30 ≤ d0`, `logb₂(1/ρ) ≤ (d0+2)²`, `logb₂(#Γ) ≤ (d0+2)²`,
the ∀`Δ,ρ'` bound `logb₂(2π(#(Γ∪Δ)+1)) ≤ (d0+2)²`, the ∀`Δ,ρ'`
uniform floor at this `Dpar`, and the ∀`Δ,ρ'` h85 rank clause at
this `Dpar`. Proof: Sub384 `hpof279_discharge283` at
`K63_278, C10_278 = 269·K63_278, Cd2_278 = 269, Cr_278 = 0`
(`K63_278_ge525` is Sub385). -/
theorem hpof283_pointwise284 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ}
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
    (Dpar : ℕ) (K : ℝ)
    (hfit : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
      1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
      ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
      (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
        (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hd030 : 30 ≤ d0)
    (hρlog : Real.logb 2 (1 / ρ) ≤ (d0 + 2) ^ 2)
    (hrΓlog : Real.logb 2 (Γ.card : ℝ) ≤ (d0 + 2) ^ 2)
    (hRlog : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
        ≤ (d0 + 2) ^ 2)
    (hfloor : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
        / (8000000 * (Γ.card : ℝ) ^ 2
          * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))
        ≤ ρ')
    (hrank85 : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
        + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) :
    ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
        (θ' : ∀ i, ZMod (Ns' i)),
        IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
        P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
        (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
            (2 : ℝ) ^ (-(C10_278 * (d0 + 2) ^ 10
              + Cd2_278 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr_278 * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ (P.card : ℝ) := by
  have hΓpos : (0 : ℝ) < (Γ.card : ℝ) := by
    have h : 0 < Γ.card := lt_of_lt_of_le (by norm_num) hΓ1
    exact_mod_cast h
  have hC10 : ((268 : ℝ) + 1) * (K63_278 : ℝ) ≤ C10_278 := by
    show ((268 : ℝ) + 1) * (K63_278 : ℝ) ≤ 269 * (K63_278 : ℝ)
    norm_num
  have hCd2 : (268 : ℝ) + 1 ≤ Cd2_278 := by
    show (268 : ℝ) + 1 ≤ 269
    norm_num
  have hCr : (0 : ℝ) ≤ Cr_278 := by
    show (0 : ℝ) ≤ 0
    norm_num
  exact Erdos787Analytic.Sub384Hfit.hpof279_discharge283
    hprime hinj hρpos hρle1 hΓle hΓpos hd030 K63_278_ge525 hfit.1
    hC10 hCd2 hCr hρlog hrΓlog hRlog hfloor hrank85

/-- **Pointwise `hpof283` with the two rank-log inputs discharged**:
`logb₂(#Γ)` and `∀Δ logb₂(2π(#(Γ∪Δ)+1))` follow from
`#Γ ≤ Rmax272 K63_278 (d0+2)` and `Lb272 K63_278 + 4 ≤ d0+2`
(§2) plus the h85 rank clause at this `Dpar` (Sub384
`rank_h85_pow4283`). Remaining: `30≤d0`, `logb₂(1/ρ)`, ∀`Δ` floor,
∀`Δ` h85 rank. -/
theorem hpof283_pointwise_of_bounds284 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ}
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
    (Dpar : ℕ) (K : ℝ)
    (hfit : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
      1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
      ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
      (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
        (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hd030 : 30 ≤ d0)
    (hΓbound : (Γ.card : ℝ) ≤ Rmax272 K63_278 (d0 + 2))
    (hLb4 : Lb272 K63_278 + 4 ≤ d0 + 2)
    (hρlog : Real.logb 2 (1 / ρ) ≤ (d0 + 2) ^ 2)
    (hfloor : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
        / (8000000 * (Γ.card : ℝ) ^ 2
          * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))
        ≤ ρ')
    (hrank85 : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
        + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) :
    ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
        (θ' : ∀ i, ZMod (Ns' i)),
        IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
        P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
        (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
            (2 : ℝ) ^ (-(C10_278 * (d0 + 2) ^ 10
              + Cd2_278 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr_278 * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ (P.card : ℝ) := by
  have hΓpos : (0 : ℝ) < (Γ.card : ℝ) := by
    have h : 0 < Γ.card := lt_of_lt_of_le (by norm_num) hΓ1
    exact_mod_cast h
  have hrΓlog : Real.logb 2 (Γ.card : ℝ) ≤ (d0 + 2) ^ 2 :=
    logb_card_le284 hd0 hΓpos hΓbound (by linarith [hLb4])
  have hRlog : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
        ≤ (d0 + 2) ^ 2 := by
    intro Δ ρ' h1 h2 h3
    exact logb_rank_le284 hd0 hLb4 hΓbound
      (Erdos787Analytic.Sub384Hfit.rank_h85_pow4283 K63_278_ge525 hd0
        hfit.1 (hrank85 Δ ρ' h1 h2 h3))
  exact hpof283_pointwise284 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2 hdens hd0 hh hΓeq hρeq hηpos hηρ2 hexp0 hexp Dpar K hfit
    hd030 hρlog hrΓlog hRlog hfloor hrank85

/-- **Pointwise `hpof283` with `logb₂(1/ρ)` also discharged** from
a sandwich lower bound `πδ/6 ≤ ρ`, `δ = (1/512)/(2·rn)`,
`rn ≤ Rmax272 K63_278 (d0+2)`, `Lb272 K63_278 + 11 ≤ d0+2`
(`rhoLog_le_of_sandwich284`). Remaining: `30≤d0`, rank bound +
`Lb272` threshold, ∀`Δ` floor, ∀`Δ` h85 rank. -/
theorem hpof283_pointwise_of_sandwich284 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ δ rn : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ}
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
    (Dpar : ℕ) (K : ℝ)
    (hfit : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
      1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
      ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
      (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
        (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hd030 : 30 ≤ d0)
    (hΓbound : (Γ.card : ℝ) ≤ Rmax272 K63_278 (d0 + 2))
    (hLb11 : Lb272 K63_278 + 11 ≤ d0 + 2)
    (hδpos : 0 < δ) (hrnpos : 0 < rn)
    (hρge : Real.pi * δ / 6 ≤ ρ) (hδeq : δ = (1 / 512) / (2 * rn))
    (hrnbound : rn ≤ Rmax272 K63_278 (d0 + 2))
    (hfloor : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
        / (8000000 * (Γ.card : ℝ) ^ 2
          * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))
        ≤ ρ')
    (hrank85 : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
        + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) :
    ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
        (θ' : ∀ i, ZMod (Ns' i)),
        IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
        P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
        (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
            (2 : ℝ) ^ (-(C10_278 * (d0 + 2) ^ 10
              + Cd2_278 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr_278 * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ (P.card : ℝ) :=
  hpof283_pointwise_of_bounds284 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2 hdens hd0 hh hΓeq hρeq hηpos hηρ2 hexp0 hexp Dpar K hfit
    hd030 hΓbound (by linarith [hLb11])
    (rhoLog_le_of_sandwich284 hd0 hδpos hrnpos hρge hδeq hrnbound hLb11)
    hfloor hrank85

/-- **`hpof283_discharge284`** — the Sub385 field `DblEtaPof283`
verbatim, modulo exactly the remaining-input bundle `hrem_all`
(per preserved instance and `Dpar`): `30 ≤ d0`,
`logb₂(1/ρ) ≤ (d0+2)²`, `logb₂(#Γ) ≤ (d0+2)²`, ∀`Δ,ρ'`
`logb₂(2π(#(Γ∪Δ)+1)) ≤ (d0+2)²`, the ∀`Δ,ρ'` uniform floor, and
the ∀`Δ,ρ'` h85 rank clause. The first three log inputs are
discharged from rank/`Lb272`/sandwich bounds in
`hpof283_pointwise_of_bounds284` / `..._of_sandwich284`; the
∀`Δ` floor/rank clauses are dischargeable only at an
h85-produced `(Δ,ρ')` (Sub330 `rho'_floor_uniform271` shape),
not for arbitrary `Δ,ρ'` — see report. -/
theorem hpof283_discharge284
    (hrem_all : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ}
      {X Y : Finset (∀ i, ZMod (Ns' i))}
      (hh : Stage2Preserved279 A2 (1 / 4) X Y),
      hh.Γ = Γ → hh.ρ = ρ → 0 ≤ d0 → ∀ (Dpar : ℕ),
      30 ≤ d0 ∧ Real.logb 2 (1 / ρ) ≤ (d0 + 2) ^ 2
        ∧ Real.logb 2 (Γ.card : ℝ) ≤ (d0 + 2) ^ 2
        ∧ (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
              ≤ (d0 + 2) ^ 2)
        ∧ (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
              / (8000000 * (Γ.card : ℝ) ^ 2
                * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
                    + 4 * Real.log 2))) ≤ ρ')
        ∧ (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
              + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
                  + 4 * Real.log 2))) :
    DblEtaPof283 := by
  intro r' Ns' instNs' Γ ρ A2 d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdens hd0 X Y hh hΓeq hρeq hηpos hηρ2 hexp0 hexp Dpar K hfit
  haveI : ∀ i, NeZero (Ns' i) := instNs'
  obtain ⟨hd030, hρlog, hrΓlog, hRlog, hfloor, hrank85⟩ :=
    hrem_all hh hΓeq hρeq hd0 Dpar
  exact hpof283_pointwise284 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdens hd0 hh hΓeq hρeq hηpos hηρ2 hexp0 hexp Dpar K hfit
    hd030 hρlog hrΓlog hRlog hfloor hrank85

end Erdos787Analytic.Sub389Hfit283

-- Upstream evidence checks (verbatim shapes consumed above).
#check @Erdos787Analytic.Sub385Capstone10.DblEtaFit283
#check @Erdos787Analytic.Sub385Capstone10.DblEtaPof283
#check @Erdos787Analytic.Sub385Capstone10.K63_278_ge525
#check @Erdos787Analytic.Sub384Hfit.hfit279_discharge283
#check @Erdos787Analytic.Sub384Hfit.hpof279_discharge283
#check @Erdos787Analytic.Sub384Hfit.rank_h85_pow4283
#check @Erdos787Analytic.Sub371Stage2Preserved.eta_fit_preserved279
#check @Erdos787Analytic.Sub371Stage2Preserved.DparNat_pow4_le_preserved279
#check @Erdos787Analytic.Sub355DblEta2.X_density_of_stage2_276
#check @Erdos787Analytic.Sub355DblEta2.eta_le_of_Bsmall276
#check @Erdos787Analytic.Sub326DblEta.Dbl269
#check @Erdos787Analytic.Sub372RankCap.Dpar279_pow4_le279

#print axioms Erdos787Analytic.Sub389Hfit283.preserved_n_ge_257284
#print axioms Erdos787Analytic.Sub389Hfit283.hfit283_pointwise284
#print axioms Erdos787Analytic.Sub389Hfit283.hfit283_discharge284
#print axioms Erdos787Analytic.Sub389Hfit283.logb_rank_le284
#print axioms Erdos787Analytic.Sub389Hfit283.rhoLog_le_of_sandwich284
#print axioms Erdos787Analytic.Sub389Hfit283.hpof283_pointwise284
#print axioms Erdos787Analytic.Sub389Hfit283.hpof283_pointwise_of_sandwich284
#print axioms Erdos787Analytic.Sub389Hfit283.hpof283_discharge284
