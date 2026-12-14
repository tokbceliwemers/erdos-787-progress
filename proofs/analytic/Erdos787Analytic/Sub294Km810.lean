import Erdos787Analytic.Sub291Km89Stage
import Erdos787Analytic.Sub281Km6
import Erdos787Analytic.Sub292Km85Dyadic
import Erdos787Analytic.Sub289Km77

/-!
# Sub264 (KM §8, Prop 8.10): obtaining a nice configuration -- DRAFT ONLY

Scratch only: `C:\Temp\opencode\sub264_km810.lean` (+ report
`C:\Temp\opencode\sub264_km810.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. **Draft-only round:
not compiled** (full-tree `verify_all.py` running elsewhere; do not run
lake/lean/elan on this file in this round). No `sorry`/`native_decide`:
every unproved analytic input is an explicit hypothesis whose type is
copied verbatim from the cited in-tree theorem (see §5--§6).

Paper: Kelley--Meka, arXiv:2302.05537v6, §8 "Proof of Lemma 6.5 and
Lemma 6.6" (tex lines 2250--2669). Numbering (shared counter, counted
in Sub261 report §0): informative 8.1--8.3, Lem 8.4 `svr-local`,
Lem 8.5 Schoen--Sisask, Defs 8.6/8.7 upper portion/middle slice,
Def 8.8 nice configuration, Prop 8.9 `embedding`, **Prop 8.10
`obtaining-nice-config`** (tex 2570--2586 statement, 2587--2669 proof).

Contents:
* §1 prefix versions of Sub281Km6 §4 iteration bounds
  (`density_iter_prefix810`, `dim_iter_prefix810`,
  `logsize_iter_prefix810`: steps only assumed below the terminal
  index, as in the paper's greedy chains);
* §2 the abstract termination skeleton (`exists_terminal810`):
  step-or-terminal at every index + densities `≤ 1` gives a terminal
  index `n` with `n·log(1+γ) ≤ d·log 2` (via Sub281
  `log_steps_bound261`, i.e. `n ≤ log_{1+γ}(1/δ)`, `δ = 2^{-d}`),
  rank bound `r_n ≤ r_0 + n·K·d^c` and size bound `s_0 - n·L ≤ s_n`;
  corollaries at Lem 6.6 constants (`c = 8`, `γ = 2^{-10}`):
  `rank_bound_c8_810` (`r_n ≤ O(d^9)`) and `size_bound_paper810`
  (three-term loss of Thm 6.1's proof, `O(d^{12})` exponent);
* §3 Prop 8.10 as a step-outcome predicate (`Prop810Outcome810`,
  `IsNice810` = Def 8.8, `TerminalCfg810` = spread-or-many at
  Lem 6.6 constants), with box/`φ`/`A` data in Sub281's
  `IsGoodIncrement261` shape;
* §4 the nice branch composed through Prop 8.9 + Lem 8.4:
  `nice_then_increment810` is exactly Sub291Km89Stage's
  `prop89_then_lemma84_of_stage12_263` (hence Sub288Km8's
  `prop89_then_lemma84_pullback262`): density factor `(1+1/32)`
  relative to the nice configuration, Freiman-2 pullback, `rPlus262`
  preservation; factor lemmas at `ε = 2^{-9}` giving the unified
  `(1+2^{-10})` increment of Lemma 6.6;
* §5 Lem 8.4 modulo stage 3 only (`Stage3Input810` verbatim =
  Sub288's `hstage3`; `lemma84_modulo_stage3_810` = Sub291's
  `lemma84_of_stage12_263`);
* §6 the two named stage-3 gaps as explicit hypothesis types:
  `Lem85CSInput810` (the `hcs263`/`hD263` hypotheses of Sub292's
  `exists_km85_budget_fixed263`, Croot--Sisask almost-period set)
  and `Prop77Gap810` (rank-1 base + `OneStep263` at every rank,
  the Minkowski content behind Sub289's
  `prop77_of_prodDirichlet263`), plus the schematic
  doubling/averaging gap `Stage3AssemblyGap810`.

Not proved here (see report for the full gap list with line refs):
Prop 8.10's proof itself (prime choice, fixing small coordinates,
Markov pruning, subcube restriction, smoothing expectations);
Prop 8.9's derivation of `hnorm` from niceness (3)+(4) and the Bohr
identification of `{2φ(b)}`; stage 3 of Lem 8.4 (Lem 8.5 +
Prop 7.7 instantiation, doubling estimates, translate averaging);
the dependent-choice assembly of the greedy sequence from the
one-step outcomes (the scalar sequences `μ, rseq, s` are assumed
given, as in Sub281 §4); the labelling homomorphism of Ex 7.12
packaging the pullback as an `IsGoodIncrement261`. Nothing here
discharges `KMInput230` (Sub230).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub289Km77
open Erdos787Analytic.Sub292Km85Dyadic

namespace Erdos787Analytic.Sub294Km810

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Prefix iteration bounds (Sub281Km6 §4, steps below `n` only)

Paper Prop 6.4 / Thm 6.1 greedy chains: the step inequalities are
only available at indices before termination. These are the prefix
analogues of Sub281's `density_iter261` / `dim_iter261` /
`logsize_iter261` (same induction pattern). -/

/-- Density multiplies by `≥ (1+γ)` at each step below `n`. -/
theorem density_iter_prefix810 {μ : ℕ → ℝ} {γ : ℝ} (hγ : 0 ≤ 1 + γ) :
    ∀ n, (∀ i, i < n → (1 + γ) * μ i ≤ μ (i + 1)) →
      (1 + γ) ^ n * μ 0 ≤ μ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have hn := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hstep := h n (Nat.lt_succ_self n)
    calc (1 + γ) ^ (n + 1) * μ 0 = (1 + γ) * ((1 + γ) ^ n * μ 0) := by ring
      _ ≤ (1 + γ) * μ n := mul_le_mul_of_nonneg_left hn hγ
      _ ≤ μ (n + 1) := hstep

/-- Rank grows by `≤ K·d^c` at each step below `n` (Def 6.3(3)). -/
theorem dim_iter_prefix810 {rseq : ℕ → ℕ} {K c : ℕ} {d : ℝ} :
    ∀ n, (∀ i, i < n → (rseq (i + 1) : ℝ) ≤ (rseq i : ℝ) + (K : ℝ) * d ^ c) →
      (rseq n : ℝ) ≤ (rseq 0 : ℝ) + (n : ℝ) * ((K : ℝ) * d ^ c) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have hn := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hstep := h n (Nat.lt_succ_self n)
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [hstep, hn]

/-- `log₂`-size drops by `≤ L` at each step below `n` (Def 6.3(4)
with the uniform per-step loss `L`, as in Sub281 `logsize_iter261`). -/
theorem logsize_iter_prefix810 {s : ℕ → ℝ} {L : ℝ} :
    ∀ n, (∀ i, i < n → s i - L ≤ s (i + 1)) →
      s 0 - (n : ℝ) * L ≤ s n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have hn := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hstep := h n (Nat.lt_succ_self n)
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [hstep, hn]

/-! ## §2. Abstract termination skeleton

`TerminalAt i` is the termination predicate at step `i` (concretely
`TerminalCfg810` of §3: spread, or many 3-progressions already).
Hypotheses: at every index either terminal or a density increment
`μ_{i+1} ≥ (1+γ)·μ_i` (Lem 8.4 output form: `γ = 1/32` on the nice
branch, unified `γ = 2^{-10}` after §4's factors); rank/size steps
only at non-terminal indices (Def 6.3(3)(4) shape); `μ_0 ≥ 2^{-d}`
and all densities `≤ 1` (`density261_le_one`, Sub281). Conclusion:
a terminal index `n` with the three quantitative bounds. The step
count is `n ≤ log_{1+γ}(1/δ)` for `δ = μ_0 ≥ 2^{-d}` (Sub281
`log_steps_bound261`). -/

theorem exists_terminal810 {TerminalAt : ℕ → Prop} {μ : ℕ → ℝ}
    {rseq : ℕ → ℕ} {s : ℕ → ℝ} {γ d L : ℝ} {K c : ℕ}
    (hγ : 0 < γ) (hμ0pos : 0 < μ 0) (hμ0 : (2 : ℝ) ^ (-d) ≤ μ 0)
    (hμle : ∀ i, μ i ≤ 1)
    (hstep : ∀ i, TerminalAt i ∨ (1 + γ) * μ i ≤ μ (i + 1))
    (hrank : ∀ i, ¬ TerminalAt i →
      (rseq (i + 1) : ℝ) ≤ (rseq i : ℝ) + (K : ℝ) * d ^ c)
    (hsize : ∀ i, ¬ TerminalAt i → s i - L ≤ s (i + 1)) :
    ∃ n, TerminalAt n
      ∧ (n : ℝ) * Real.log (1 + γ) ≤ d * Real.log 2
      ∧ (rseq n : ℝ) ≤ (rseq 0 : ℝ) + (n : ℝ) * ((K : ℝ) * d ^ c)
      ∧ s 0 - (n : ℝ) * L ≤ s n := by
  classical
  -- Existence of *some* terminal index: otherwise densities grow
  -- by `(1+γ)` forever and exceed `1` (Archimedean step via
  -- `exists_pow_lt_of_lt_one`, as in Sub291 stage2).
  have hex : ∃ n, TerminalAt n := by
    by_contra hcon
    push_neg at hcon
    have hstep' : ∀ i, (1 + γ) * μ i ≤ μ (i + 1) :=
      fun i => (hstep i).resolve_left (hcon i)
    have h1γ : (0 : ℝ) < 1 + γ := by linarith
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (μ 0)⁻¹
      (show (1 : ℝ) < 1 + γ by linarith)
    have hgt1 : (1 : ℝ) < μ 0 * (1 + γ) ^ N := by
      have hlt := mul_lt_mul_of_pos_left hN hμ0pos
      rw [mul_inv_cancel₀ (ne_of_gt hμ0pos)] at hlt
      exact hlt
    have hdensN := density_iter261 (by linarith : (0 : ℝ) ≤ 1 + γ) hstep' N
    have hcomm : μ 0 * (1 + γ) ^ N = (1 + γ) ^ N * μ 0 := mul_comm _ _
    rw [hcomm] at hgt1
    have hle1 := le_trans hdensN (hμle N)
    linarith
  -- First terminal index (`Nat.find`): steps hold below it.
  set n := Nat.find hex with hndef
  have hnterm : TerminalAt n := Nat.find_spec hex
  have hmin : ∀ i, i < n → ¬ TerminalAt i :=
    fun i hi ht => (not_lt_of_ge (Nat.find_min' hex ht)) hi
  have hsteps : ∀ i, i < n → (1 + γ) * μ i ≤ μ (i + 1) :=
    fun i hi => (hstep i).resolve_left (hmin i hi)
  have hdens := density_iter_prefix810 (by linarith) n hsteps
  have hle1 : μ 0 * (1 + γ) ^ n ≤ 1 := by
    rw [mul_comm]
    exact le_trans hdens (hμle n)
  refine ⟨n, hnterm, ?_, ?_, ?_⟩
  · exact log_steps_bound261 hγ hμ0 hle1
  · exact dim_iter_prefix810 n (fun i hi => hrank i (hmin i hi))
  · exact logsize_iter_prefix810 n (fun i hi => hsize i (hmin i hi))

/-- Step count in `log_{1+γ}` form: `n ≤ log_{1+γ}(2^d)`, i.e.
`n ≤ log_{1+γ}(1/δ)` for the initial density lower bound `δ = 2^{-d}`
(paper Prop 6.4: `n ≤ d/ε`; at `γ = 2^{-10}`, `n ≤ O(d)`). -/
theorem steps_le_log_div810 {γ d : ℝ} (hγ : 0 < γ) {n : ℕ}
    (h : (n : ℝ) * Real.log (1 + γ) ≤ d * Real.log 2) :
    (n : ℝ) ≤ (d * Real.log 2) / Real.log (1 + γ) := by
  rw [le_div_iff₀ (Real.log_pos (show (1 : ℝ) < 1 + γ by linarith))]
  exact h

/-- Terminal rank at Lemma 6.6 constants (`c = 8`: per-step
`r' ≤ r + O(d^8)`, Thm 6.1 proof): with `n ≤ C_d·d` steps,
`r_n ≤ r_0 + C_d·K·d^9` -- the paper's `r_n ≤ O(d^9)` (from
`r_0 = 1`, hidden constants in `K, C_d`). -/
theorem rank_bound_c8_810 {r0 rn n : ℕ} {K d Cd : ℝ}
    (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hstep : (rn : ℝ) ≤ (r0 : ℝ) + (n : ℝ) * (K * d ^ 8))
    (hn : (n : ℝ) ≤ Cd * d) :
    (rn : ℝ) ≤ (r0 : ℝ) + Cd * K * d ^ 9 := by
  have h1 : (n : ℝ) * (K * d ^ 8) ≤ (Cd * d) * (K * d ^ 8) :=
    mul_le_mul_of_nonneg_right hn (mul_nonneg hK (pow_nonneg hd 8))
  have heq : (Cd * d) * (K * d ^ 8) = Cd * K * d ^ 9 := by ring
  linarith

/-- Terminal size at Thm 6.1's three-term per-step loss
(`n·O(r_n lg r_n) + n·O(d²r_n) + n·O(d^{10})`, tex 1891): with the
uniform loss `L` bounded by the displayed expression (constants
`C10, Cd2, Cr` symbolic for the paper's `O(·)` in
`|A'| ≥ r^{-O(r)}·2^{-O(d²r)}·2^{-O(d^{10})}|A|`, Lemma 6.6) and
`n ≤ C_step·d`, `s_n ≥ s_0 - C_step·d·L_paper` -- the
`lg|A_n| ≥ lg N - O(d^{12})` bound once `r_n ≤ O(d^9)` is inserted
(`d·d²·r_n = O(d^{12})`, `d·d^{10} = O(d^{11})`,
`d·r_n·lg r_n = O(d^{10} log d)`). -/
theorem size_bound_paper810 {s0 sn L : ℝ} {n : ℕ}
    {Cstep d rn C10 Cd2 Cr : ℝ}
    (hd : 0 ≤ d) (hCstep : 0 ≤ Cstep) (hrn : 1 ≤ rn)
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hcore : s0 - (n : ℝ) * L ≤ sn) (hL0 : 0 ≤ L)
    (hL : L ≤ C10 * d ^ 10 + Cd2 * d ^ 2 * rn + Cr * rn * Real.logb 2 rn)
    (hn : (n : ℝ) ≤ Cstep * d) :
    s0 - (Cstep * d)
        * (C10 * d ^ 10 + Cd2 * d ^ 2 * rn + Cr * rn * Real.logb 2 rn)
      ≤ sn := by
  have hLnn : (0 : ℝ) ≤ C10 * d ^ 10 + Cd2 * d ^ 2 * rn + Cr * rn * Real.logb 2 rn := by
    have hlogb : (0 : ℝ) ≤ Real.logb 2 rn :=
      Real.logb_nonneg (by norm_num) hrn
    positivity
  have h1 : (n : ℝ) * L ≤ (Cstep * d)
      * (C10 * d ^ 10 + Cd2 * d ^ 2 * rn + Cr * rn * Real.logb 2 rn) :=
    mul_le_mul hn hL hL0 (mul_nonneg hCstep hd)
  linarith

/-! ## §3. Prop 8.10 outcome and Def 8.8 niceness (step data)

Paper Prop 8.10 (tex 2570--2586, verbatim in the report): fix
`ε ∈ (0,1/10]`, `δ := ε/2r`; `A ⊆ ∏[N_i]` of density `μ`. Either
`≥ r^{-O(r)}·μ·|A|²` solutions of `x+y = 2z`, or `A' ⊆ A` and a
Freiman homomorphism (all orders) `φ : A' → P' ⊆ ℤ^{r'}` with
`|A'| ≥ r^{-O(r)}|A|`, `r' ≤ r`, and either (i) `δ`-nice with
`μ' ≥ (1-5ε)μ`, or (ii) `μ' ≥ (1+ε/2)μ`. The hidden `O(·)`
constants are symbolic parameters `Cprog, Csize` (paper: implied
constants may depend on `ε`). Freiman is at order 2 (Sub281
`Freiman2Hom261`); the paper's all-orders maps in its proof are
translations/projections -- see report gap G1. -/

/-- **KM Definition 8.8 (nice configuration)**, in Sub281/Sub288
language: `Ns` distinct odd primes; `A ⊆ ∏[N_i]` in the upper
portion `∏[2δN_i, N_i]` (Defs 8.6/8.7); the weighted middle-slice
density `𝔼_{b,b'} 𝟙_A(v+b-b') ≥ μ/2` over `b,b' ∈ ∏[-m_i,m_i]`
(`cubeBox263`, Sub291) with `v_i = ⌊(1/2+δ/2)N_i⌋`,
`m_i = ⌊δN_i/3⌋₊`; and `max_{z∈A} R_A(2z) ≤ (μ/4)|A|` (`rPlus262`,
Sub288). -/
def IsNice810 {r : ℕ} (δ : ℝ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ)) :
    Prop :=
  (∀ i, Nat.Prime (Ns i) ∧ Ns i ≠ 2) ∧ Function.Injective Ns
    ∧ A ⊆ box261 Ns
    ∧ (∀ x ∈ A, ∀ i, 2 * δ * (Ns i : ℝ) ≤ (x i : ℝ))
    ∧ (density261 A (box261 Ns)) / 2
        ≤ ((cubeBox263 (fun i => ⌊δ * (Ns i : ℝ) / 3⌋₊)).card : ℝ)⁻¹
          * ((cubeBox263 (fun i => ⌊δ * (Ns i : ℝ) / 3⌋₊)).card : ℝ)⁻¹
          * ∑ b ∈ cubeBox263 (fun i => ⌊δ * (Ns i : ℝ) / 3⌋₊),
            ∑ b' ∈ cubeBox263 (fun i => ⌊δ * (Ns i : ℝ) / 3⌋₊),
              (if (fun i => ⌊(1 / 2 + δ / 2) * (Ns i : ℝ)⌋) + b - b' ∈ A
                then (1 : ℝ) else 0)
    ∧ ∀ z ∈ A, (rPlus262 A (z + z) : ℝ)
        ≤ (density261 A (box261 Ns) / 4) * (A.card : ℝ)

/-- **Prop 8.10 outcome** (statement form): many 3-progressions, or
a Freiman-2 relabelling `φ : A' → box Ns'` with either a nice image
at density `≥ (1-5ε)μ` or an incremented image at density
`≥ (1+ε/2)μ`; `r' ≤ r`, `|A'| ≥ r^{-Csize·r}|A|` symbolic. This is
the exact step consumed by Lemma 6.6's proof (tex 2302--2310 at
`ε = 2^{-9}`) and by §2's skeleton. -/
def Prop810Outcome810 {r : ℕ} (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ))
    (ε Cprog Csize : ℝ) : Prop :=
  (r : ℝ) ^ (-(Cprog * (r : ℝ))) * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
      ≤ (midCount261 A : ℝ)
    ∨ ∃ (r' : ℕ) (Ns' : Fin r' → ℕ) (A' : Finset (Fin r → ℤ))
        (φ : (Fin r → ℤ) → (Fin r' → ℤ)),
        A' ⊆ A ∧ (∀ a ∈ A', φ a ∈ box261 Ns') ∧ Freiman2Hom261 A' φ
          ∧ r' ≤ r
          ∧ (r : ℝ) ^ (-(Csize * (r : ℝ))) * (A.card : ℝ) ≤ (A'.card : ℝ)
          ∧ (((1 - 5 * ε) * density261 A (box261 Ns)
                ≤ (A'.card : ℝ) / ((box261 Ns').card : ℝ)
              ∧ IsNice810 (ε / (2 * (r : ℝ))) Ns' (A'.image φ))
            ∨ ((1 + ε / 2) * density261 A (box261 Ns)
                ≤ (A'.card : ℝ) / ((box261 Ns').card : ℝ)))

/-- Terminal configurations at Lemma 6.6 constants (`ε = 2^{-10}`,
`c = 8` in Def 6.3): spread (Sub281 `IsSpread261`, no
`(1+2^{-10})`-good increment with parameters `(K,8)`) or already
many 3-progressions. This is the `TerminalAt` of §2 instantiated
at a fixed configuration. -/
def TerminalCfg810 {r : ℕ} (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ))
    (K : ℕ) (d Cprog : ℝ) : Prop :=
  IsSpread261 Ns A (1 / 1024) K 8 d
    ∨ (r : ℝ) ^ (-(Cprog * (r : ℝ))) * density261 A (box261 Ns)
        * (A.card : ℝ) ^ 2 ≤ (midCount261 A : ℝ)

/-! ## §4. Nice branch: one Lem 6.6 step through Prop 8.9 + Lem 8.4

`nice_then_increment810` is Sub291Km89Stage's
`prop89_then_lemma84_of_stage12_263` verbatim (signature lines
752--782 of that file; stages 1--2 discharged in-tree there, stage 3
is `hstage3`, §5 below): from the Prop 8.9 norm output
`‖A2⋆A2‖_{k,B⋆B} ≥ 1+1/4` for the regular Bohr set
`B = bohrSet Γ ρ`, `IsSafe262 A0 φ B` and additivity of `φ`, one
gets a proper progression `P ⊆ B+θ` with density factor
`(1+1/32)` for `A2`, the Freiman-2 pullback on `A0 ∩ φ⁻¹(P)`, and
`rPlus262` preservation. This is the `(1+1/32)` increment of
Sub288's `prop89_then_lemma84_pullback262` (ε₀ = 1/4 in
`lemma84_of_inputs262`). -/

theorem nice_then_increment810
    {H K : Type*} [AddCommGroup H] [AddCommGroup K]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    {A0 : Finset H} {φ : H → K}
    {Γ : Finset (AddChar K ℂ)} {ρ : ℝ} {A2 : Finset K} {k : ℕ}
    (hA2 : A2.Nonempty) (hρ : 0 ≤ ρ) (hΓ : 1 ≤ Γ.card)
    (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hsafe : IsSafe262 A0 φ (bohrSet Γ ρ))
    (hφadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hnorm : 1 + (1 / 4 : ℝ) ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A2) k)
    {rbound sbound : ℝ}
    (hstage3 : ∀ {X Y : Finset K}, X.Nonempty → Y.Nonempty
      → innerExp259 (convR260 (densR259 X) (densR259 Y))
          (subInd262 A2 ((1 / 4 : ℝ) / 4)) ≤ ((1 / 4 : ℝ) / 4) / 8
      → ∃ P : Finset K, ∃ r' : ℕ, ∃ θ' : K, IsProperProg262 P r'
          ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧ (r' : ℝ) ≤ rbound
          ∧ sbound ≤ (P.card : ℝ)
          ∧ ∃ P' : Finset K, ∃ t : K, P' = P.image (fun p => p + t)
              ∧ P'.Nonempty
              ∧ innerExp259 (densR259 P') (subInd262 A2 ((1 / 4 : ℝ) / 4))
                  ≤ ((1 / 4 : ℝ) / 4) / 4) :
    ∃ P : Finset K, ∃ r' : ℕ, ∃ θ : K, IsProperProg262 P r'
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ) ∧ (r' : ℝ) ≤ rbound
      ∧ sbound ≤ (P.card : ℝ)
      ∧ (1 + 1 / 32) * ((A2.card : ℝ) / (Fintype.card K : ℝ))
          ≤ ((A2 ∩ P).card : ℝ) / (P.card : ℝ)
      ∧ Freiman2HomG262 (A0.filter (fun x => φ x ∈ P)) φ
      ∧ ∀ z ∈ A0.filter (fun x => φ x ∈ P),
          rPlus262 ((A0.filter (fun x => φ x ∈ P)).image φ) (φ z + φ z)
            = rPlus262 (A0.filter (fun x => φ x ∈ P)) (z + z) :=
  prop89_then_lemma84_of_stage12_263 hA2 hρ hΓ hk hreg hsafe hφadd
    hnorm hstage3

/-- Nice-branch factor composed with Prop 8.10 retention at the
Lemma 6.6 application `ε = 2^{-9}` (tex 2302, 2323):
`(1+1/32)(1-5·2^{-9}) ≥ 1+1/50`. -/
theorem factor_nice810 :
    (1 : ℝ) + 1 / 50 ≤ (1 + 1 / 32) * (1 - 5 * (1 / 512)) := by norm_num

/-- Unified Lemma 6.6 increment `γ = 2^{-10}`: both Prop 8.10
branches at `ε = 2^{-9}` give density factor `≥ 1+2^{-10}` relative
to the previous configuration (direct branch: `1+ε/2 = 1+2^{-10}`
exactly; nice branch: `factor_nice810`). This `γ` feeds §2. -/
theorem factor_unified810 :
    (1 : ℝ) + 1 / 1024 ≤ (1 + 1 / 32) * (1 - 5 * (1 / 512))
      ∧ (1 : ℝ) + 1 / 1024 ≤ 1 + (1 / 512) / 2 := by norm_num

/-! ## §5. Lem 8.4 modulo stage 3 (the exact remaining slot)

`Stage3Input810` is Sub288Km8's `hstage3` verbatim (the Lem 8.5 +
Prop 7.7 + translate-averaging package of `lemma84_of_inputs262`,
lines 663--672 there; also `lemma84_of_stage12_263` in Sub291,
lines 721--730). `lemma84_modulo_stage3_810` is Sub291's
`lemma84_of_stage12_263` with that slot named. -/

/-- **Stage-3 input of Lem 8.4** (`svr-local`), verbatim from
Sub288 `lemma84_of_inputs262`: from `⟨X*Y, subInd262 A (ε0/4)⟩
≤ (ε0/4)/8`, a proper progression `P ⊆ B+θ'` of rank `≤ rbound`,
size `≥ sbound`, and a translate `P'` with
`⟨P', subInd262 A (ε0/4)⟩ ≤ (ε0/4)/4`. -/
def Stage3Input810 (A B : Finset G) (k : ℕ) (ε0 rbound sbound : ℝ) : Prop :=
  ∀ {X Y : Finset G}, X.Nonempty → Y.Nonempty
    → innerExp259 (convR260 (densR259 X) (densR259 Y))
        (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8
    → ∃ P : Finset G, ∃ r' : ℕ, ∃ θ' : G, IsProperProg262 P r'
        ∧ P ⊆ B.image (fun β => β + θ') ∧ (r' : ℝ) ≤ rbound
        ∧ sbound ≤ (P.card : ℝ)
        ∧ ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t)
            ∧ P'.Nonempty
            ∧ innerExp259 (densR259 P') (subInd262 A (ε0 / 4))
                ≤ (ε0 / 4) / 4

/-- **Lem 8.4 modulo stage 3 only** (Sub291
`lemma84_of_stage12_263`): stages 1 (Cor 7.10 smoothing) and 2
(Cor 4.13 sifting) are in-tree; `hstage3 : Stage3Input810` is the
sole remaining input, packaged in §6 below. -/
theorem lemma84_modulo_stage3_810 {A : Finset G} (hA : A.Nonempty)
    {Γ : Finset (AddChar G ℂ)} {ρ ε0 : ℝ} {k : ℕ}
    (hρ : 0 ≤ ρ) (hΓ : 1 ≤ Γ.card) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hnorm : 1 + ε0 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A) k)
    {rbound sbound : ℝ}
    (hstage3 : Stage3Input810 A (bohrSet Γ ρ) k ε0 rbound sbound) :
    ∃ P : Finset G, ∃ r' : ℕ, ∃ θ : G, IsProperProg262 P r'
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ) ∧ (r' : ℝ) ≤ rbound
      ∧ sbound ≤ (P.card : ℝ)
      ∧ (1 + ε0 / 8) * ((A.card : ℝ) / (Fintype.card G : ℝ))
          ≤ ((A ∩ P).card : ℝ) / (P.card : ℝ) :=
  lemma84_of_stage12_263 hA hρ hΓ hε0 hε1 hk hreg hnorm hstage3

/-! ## §6. Stage-3 instantiation gaps (hypothesis types, exact)

Two named analytic inputs remain for `Stage3Input810`, plus the
doubling/averaging bookkeeping of Lem 8.4's proof (tex 2413--2441).
Each is stated below as a `Prop` whose type is copied from the
in-tree theorem that consumes it; no implication into
`Stage3Input810` is claimed (that assembly is the remaining work,
see report gaps G3a--G3d). -/

/-- **Lem 8.5 Croot--Sisask input** (flagged hypotheses of Sub292
`exists_km85_budget_fixed263`, lines 477--484): smoothing by
`μ_{X_T}^{(k)}` moves `1_A * 1_M * 1_L` by at most `ε`-scale
pointwise (`hcs263`, Schoen--Sisask Thm 5.1/5.2 almost-period set,
*not* in-tree at this normalization), and the density budget
`hD263`. Together with the parameter relations in
`lem85_of_cs_input810` these are exactly the hypotheses of that
theorem. -/
def Lem85CSInput810 (Γ₀ : Finset (AddChar G ℂ)) (ρ : ℝ)
    (A M L X_T : Finset G) (ε D263 : ℝ) (k : ℕ) : Prop :=
  (∀ x : G,
    ‖convExp (iterConv (densityOfSubset X_T) k)
        (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
      convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
      ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
        ((M.card : ℝ) / (Fintype.card G : ℝ))))
    ∧ 2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (X_T.card : ℝ)) +
        2 * Real.log 2 ≤ D263

/-- **KM Lemma 8.5 modulo the Croot--Sisask set**: Sub292
`exists_km85_budget_fixed263` with its `hcs263`/`hD263` packaged
as `Lem85CSInput810`. Conclusion verbatim (lines 485--502 there):
regular `B' = Bohr(Γ₀∪Δ, ρ') ⊆ Bohr(Γ₀,ρ)`, rank
`≤ #Γ₀ + 4·D263`, explicit radius floor, size `(ρ'/10)^{#Γ}·|G|
≤ |B'|`, closeness on the `1/2`-spectrum of `X_T`, and the
translation bound `≤ 4ε·(|A|/|G|)(|M|/|G|)` on `B'` (KM's `ε` is
this `4ε` after rescaling). -/
theorem lem85_of_cs_input810 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : IsRegularBohr Γ₀ ρ)
    (hdpos : 0 < (Γ₀.card : ℝ))
    {A M L X_T : Finset G} (hXTsub : X_T ⊆ bohrSet Γ₀ ρ) (hXT : X_T.Nonempty)
    (hM : M.Nonempty) (hL : L.Nonempty)
    {ε ν η D263 : ℝ} (hε0 : 0 ≤ ε) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hηdef : η = (M.card : ℝ) / (L.card : ℝ))
    (hνle : ν ≤ ε * Real.sqrt η)
    {k : ℕ} (hdecay2 : 2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η)
    (hgap : Lem85CSInput810 Γ₀ ρ A M L X_T ε D263 k) :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ),
      0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ₀ ∪ Δ) ρ' ∧
      ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + 4 * D263 ∧
      (((ρ * ν * (1 / 2 : ℝ) ^ 2) /
          (1000000 * (Γ₀.card : ℝ) ^ 2 *
            (1 + (2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (X_T.card : ℝ)) +
              2 * Real.log 2)))) ≤ 2 * ρ') ∧
      (((ρ' / 10) ^ (Γ₀ ∪ Δ).card) * (Fintype.card G : ℝ) ≤
        ((bohrSet (Γ₀ ∪ Δ) ρ').card : ℝ)) ∧
      (∀ γ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ => (1 / 2 : ℝ) ≤
            ‖fourierCoeff (densityOfSubset X_T) ψ‖),
        ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
      (∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
        ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
          4 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
            ((M.card : ℝ) / (Fintype.card G : ℝ)))) :=
  exists_km85_budget_fixed263 hρ0 hρ2 hreg hdpos hXTsub hXT hM hL
    hε0 hν0 hν1 hηdef hνle hdecay2 hgap.1 hgap.2

/-- **Prop 7.7 gap** (hypotheses of Sub289 `prodDirichlet_iterate263`
/ `prop77_of_oneSteps263`, lines 419--425 and 509--515 there):
rank-1 product base at radius `σ 1` with paper constants, and the
one-step input `OneStep263` (Sub289 lines 348--353: separated step
`y`, multiples in `Bohr(Γ,ρb)`, radius split, product bound) at
every rank for the GAPs produced by the previous step. Constructing
`OneStep263` is the Minkowski successive-minima argument
(Tao--Vu Prop 4.23); Sub289's `rankOne_gap263` and
`prodDirichlet_succ263` are proved, the base/one-step inputs are
not. -/
def Prop77Gap810 {N : ℕ} [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ))
    (σ σb : ℕ → ℝ) : Prop :=
  ProdDirichlet263 (N := N) (r := 1) Γ (σ 1)
    ∧ ∀ r (c : Fin r → ZMod N) (L : Fin r → ℕ),
      (∀ i, 0 < L i) → Set.InjOn (gapEval262 c) ↑(gapBox262 L) →
      (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ (σ r)) →
      OneStep263 (N := N) (r := r) Γ (σ r) (σb r) (σ (r + 1)) c L

/-- **KM Prop 7.7 modulo the one-step input**: Sub289
`prop77_of_oneSteps263` (via `prodDirichlet_iterate263` +
`prop77_of_prodDirichlet263`): a proper rank-`R` progression in
`Bohr(Γ, σ R)` of size `≥ (σ R/(2πR))^R·N`. Conclusion verbatim
(Sub289 lines 516--520). Note the cyclic group `ZMod N`: stage 3
needs `K = ∏ ZMod (N i)` (cyclic by CRT for distinct primes) and
the `IsProperProg262` form -- bridge lemmas missing (report G3b). -/
theorem prop77_of_gap810 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {σ σb : ℕ → ℝ}
    (hgap : Prop77Gap810 Γ σ σb) :
    ∀ R, 1 ≤ R →
      ∃ (P : Finset (ZMod N)) (a : ZMod N) (c : Fin R → ZMod N) (L : Fin R → ℕ),
        P = gapSet262 a c L ∧ IsProperGap262 a c L ∧ P ⊆ bohrSet Γ (σ R) ∧
        (∀ i, 0 < L i) ∧
        (σ R / (2 * Real.pi * (R : ℝ))) ^ R * (N : ℝ) ≤ (P.card : ℝ) :=
  fun R hR => prop77_of_oneSteps263 hgap.1 hgap.2 R hR

/-- **Doubling/averaging bookkeeping of Lem 8.4's proof**
(tex 2419--2422, 2434--2436), schematic: the doubling estimates
`|Y+B_η| ≤ 2^{O(dk)}|Y|`, `|X+Y+B_η| ≤ 2^{O(dk)}|X|` (factors
`CY, CX` symbolic) feeding Lem 8.5, and the translate averaging
`⟨P*X*Y, f⟩ ≤ (ε0/4)/4 ⇒ ⟨P', f⟩ ≤ (ε0/4)/4` for a translate `P'`
feeding Sub288's §§2--3. Instantiating these at `B_η` with the
stage-2 relative-density bounds (dropped by Sub291's stage2
packaging; present in Sub284 `cor413_local_witness262`) is part
of the stage-3 assembly gap -- see report G3a/G3c. -/
def Stage3AssemblyGap810 (A : Finset G) (ε0 CY CX : ℝ) : Prop :=
  (∀ {Y Bη : Finset G}, Y.Nonempty → Bη.Nonempty →
    (((Y ×ˢ Bη).image (fun p => p.1 + p.2)).card : ℝ) ≤ CY * (Y.card : ℝ))
    ∧ (∀ {X Y Bη : Finset G}, X.Nonempty → Y.Nonempty → Bη.Nonempty →
      (((((X ×ˢ Y).image (fun p => p.1 + p.2)) ×ˢ Bη).image
        (fun p => p.1 + p.2)).card : ℝ) ≤ CX * (X.card : ℝ))
    ∧ ∀ {P X Y : Finset G},
      innerExp259 (convR260 (convR260 (densR259 P) (densR259 X)) (densR259 Y))
          (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 4 →
      ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t) ∧ P'.Nonempty
        ∧ innerExp259 (densR259 P') (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 4

end Erdos787Analytic.Sub294Km810

#print axioms Erdos787Analytic.Sub294Km810.density_iter_prefix810
#print axioms Erdos787Analytic.Sub294Km810.dim_iter_prefix810
#print axioms Erdos787Analytic.Sub294Km810.logsize_iter_prefix810
#print axioms Erdos787Analytic.Sub294Km810.exists_terminal810
#print axioms Erdos787Analytic.Sub294Km810.steps_le_log_div810
#print axioms Erdos787Analytic.Sub294Km810.rank_bound_c8_810
#print axioms Erdos787Analytic.Sub294Km810.size_bound_paper810
#print axioms Erdos787Analytic.Sub294Km810.nice_then_increment810
#print axioms Erdos787Analytic.Sub294Km810.factor_nice810
#print axioms Erdos787Analytic.Sub294Km810.factor_unified810
#print axioms Erdos787Analytic.Sub294Km810.lemma84_modulo_stage3_810
#print axioms Erdos787Analytic.Sub294Km810.lem85_of_cs_input810
#print axioms Erdos787Analytic.Sub294Km810.prop77_of_gap810
