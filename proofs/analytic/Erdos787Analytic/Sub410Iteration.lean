import Erdos787Analytic.Sub406Step403
import Erdos787Analytic.Sub302KmAssembly
import Erdos787Analytic.Sub335Exponent

/-!
# Sub407: finite-increment iteration from a uniform arbitrary-box step

Scratch only: `C:\Temp\opencode\sub407_iteration.lean`
(+ report `C:\Temp\opencode\sub407_iteration.md`). No edits to
`proofs/`, `verify_all.py`, `README.md`, `PROOF_STATUS.md`.
No `sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub407_iteration.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

Sibling scratch `C:\Temp\opencode\sub407_arbitrarybox.lean` was absent
at the start of this patch, so the uniform step is taken as hypothesis
`UniformStep407 B` (§2 of `C:\Temp\Erdos787Handoff403.md`, lines 39-41)
with `B : ℝ` an explicit parameter (only `0 ≤ B` used). When the
sibling lands with its proposed explicit `B407`, instantiate `B := B407`.

Target: `∃ C, 0 < C ∧ Sub302KmAssembly.KMInput230le265 C`, modulo
exactly `UniformStep407 B` and `0 ≤ B`. No record/KmInputs assumption.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub230KMHp1

namespace Erdos787Analytic.Sub410Iteration

/-- Exponent coefficient `J = (2c+1)B + 1` with `c = Cstep265`. -/
noncomputable def J407 (B : ℝ) : ℝ := (2 * Cstep265 + 1) * B + 1

theorem J407_pos {B : ℝ} (hB : 0 ≤ B) : 0 < J407 B := by
  unfold J407
  have h := mul_nonneg (show (0 : ℝ) ≤ 2 * Cstep265 + 1 by
    linarith [Cstep265_nonneg]) hB
  linarith

/-- Candidate KM constant `C = (ln 2) * J * (3 / ln 2)^12`. -/
noncomputable def C407 (B : ℝ) : ℝ :=
  Real.log 2 * J407 B * (3 / Real.log 2) ^ 12

theorem C407_pos {B : ℝ} (hB : 0 ≤ B) : 0 < C407 B := by
  unfold C407
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  exact mul_pos (mul_pos hln2 (J407_pos hB))
    (pow_pos (div_pos (by norm_num) hln2) 12)

/-- **Uniform arbitrary-box step** (handoff §2, lines 39-41), with `B`
an explicit parameter. Fix `d0 ≥ 0`, `D = d0 + 2`, `K = K63_278`,
`R = max(2, r) ≤ Rmax272 K D`, `A ⊆ box261 Ns` of density
`μ ≥ 2^(-d0)`. Either the terminal bound
`m(A) ≥ 2^(-B * D^11) * μ * |A|^2`, or a successor box with density
gain `g = 1 + 1/1024`, effective rank `max(2,s) ≤ R + K * D^8`,
size `|T| ≥ 2^(-B * D^11) * |A|`, and `m(T) ≤ m(A)`. -/
def UniformStep407 (B : ℝ) : Prop :=
  ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)} {d0 : ℝ},
    0 ≤ d0 →
    ((max 2 r : ℕ) : ℝ) ≤ Rmax272 K63_278 (d0 + 2) →
    A ⊆ box261 Ns →
    (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
        ≤ (midCount261 A : ℝ)
    ∨ ∃ (s : ℕ) (Ms : Fin s → ℕ) (Ts : Finset (Fin s → ℤ)),
        Ts ⊆ box261 Ms ∧
        (1 + 1 / 1024) * density261 A (box261 Ns) ≤ density261 Ts (box261 Ms) ∧
        ((max 2 s : ℕ) : ℝ)
          ≤ ((max 2 r : ℕ) : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
        (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (A.card : ℝ) ≤ (Ts.card : ℝ) ∧
        midCount261 Ts ≤ midCount261 A

set_option maxHeartbeats 1400000 in
/-- **Finite-increment induction** from any initial box config with
`max(2, r0) ≤ 2` and density `≥ 2^(-d0)`. For every `j`: either the
desired final bound `2^(-J * D^12) * |A0|^2 ≤ m(A0)` already holds
(`J = J407 B`, `D = d0 + 2`), or there is a current box `A_j` with
`μ_j ≥ g^j * 2^(-d0)`, `|A_j| ≥ 2^(-jH) * |A0|` (`H = B * D^11`),
`max(2, r_j) ≤ 2 + j * K * D^8`, `m(A_j) ≤ m(A0)`, and `j ≤ c * d0`
(`c = Cstep265`). The last clause is forced by `μ_j ≤ 1` and is what
makes the terminal pullback exponent `(2j+1)H + d0 ≤ J * D^12`
available (via `j ≤ c * d0 ≤ c * D` and `D ≥ 2`). -/
theorem iter407 {B d0 : ℝ} (hB : 0 ≤ B) (hd0 : 0 ≤ d0) (Hstep : UniformStep407 B)
    {r0 : ℕ} {Ns0 : Fin r0 → ℕ} {A0 : Finset (Fin r0 → ℤ)}
    (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2) :
    ∀ j : ℕ,
      (2 : ℝ) ^ (-(J407 B * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2
          ≤ (midCount261 A0 : ℝ)
      ∨ ∃ (r : ℕ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ)),
          A ⊆ box261 Ns ∧
          (1 + 1 / 1024) ^ j * (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))) * (A0.card : ℝ)
            ≤ (A.card : ℝ) ∧
          ((max 2 r : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 A : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 := by
  intro j
  induction j with
  | zero =>
      refine Or.inr ⟨r0, Ns0, A0, hsub0, ?_, ?_, ?_, le_refl _, ?_⟩
      · simpa using hdens0
      · simp
      · simpa using hr0
      · simpa using mul_nonneg Cstep265_nonneg hd0
  | succ j ih =>
      rcases ih with hbound | ⟨r, Ns, A, hsub, hmu, hsize, hrank, hmid, hj⟩
      · exact Or.inl hbound
      · -- Density precondition `2^(-d0) ≤ μ_j` for the step.
        have hdensA : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) := by
          have hg1 : (1 : ℝ) ≤ (1 + 1 / 1024) ^ j := one_le_pow₀ (by norm_num)
          have h := mul_le_mul_of_nonneg_right hg1
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-d0))
          simp only [one_mul] at h
          exact h.trans hmu
        -- Rank precondition `max(2, r_j) ≤ Rmax272 K D`: from the
        -- invariant and `j ≤ c * d0 ≤ c * D`, `D ≥ 2`.
        have hmaxA : ((max 2 r : ℕ) : ℝ) ≤ Rmax272 K63_278 (d0 + 2) := by
          have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
          have hjD : (j : ℝ) ≤ Cstep265 * (d0 + 2) :=
            hj.trans (mul_le_mul_of_nonneg_left (by linarith) Cstep265_nonneg)
          have htermle : (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8
              ≤ Cstep265 * (K63_278 : ℝ) * (d0 + 2) ^ 9 := by
            calc (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8
                = (j : ℝ) * ((K63_278 : ℝ) * (d0 + 2) ^ 8) := by ring
              _ ≤ (Cstep265 * (d0 + 2)) * ((K63_278 : ℝ) * (d0 + 2) ^ 8) :=
                  mul_le_mul_of_nonneg_right hjD
                    (mul_nonneg hKnn (pow_nonneg (by linarith) 8))
              _ = Cstep265 * (K63_278 : ℝ) * (d0 + 2) ^ 9 := by ring
          have hD9 : (2 : ℝ) ≤ (d0 + 2) ^ 9 := by
            calc (2 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
              _ ≤ (d0 + 2) ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
          calc ((max 2 r : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 :=
                hrank
            _ ≤ 2 + Cstep265 * (K63_278 : ℝ) * (d0 + 2) ^ 9 := by linarith [htermle]
            _ ≤ (d0 + 2) ^ 9 + Cstep265 * (K63_278 : ℝ) * (d0 + 2) ^ 9 := by
                linarith [hD9]
            _ = Rmax272 K63_278 (d0 + 2) := by unfold Rmax272 Acoef272; ring
        rcases Hstep hd0 hmaxA hsub hdensA with
          hterm | ⟨s, Ms, Ts, hTsub, hgain, hranks, hsizes, hmids⟩
        · -- Terminal pullback to the initial set.
          refine Or.inl ?_
          have hnn1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) :=
            Real.rpow_nonneg (by norm_num) _
          have hnnμ : (0 : ℝ) ≤ density261 A (box261 Ns) := density261_nonneg _ _
          have hsq : ((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11)))
                * (A0.card : ℝ)) ^ 2 ≤ (A.card : ℝ) ^ 2 :=
            pow_le_pow_left₀
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
              hsize 2
          have hprod : (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (2 : ℝ) ^ (-d0) *
                (((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11)))) * (A0.card : ℝ)) ^ 2
              ≤ (midCount261 A : ℝ) := by
            calc (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (2 : ℝ) ^ (-d0) *
                  (((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))))
                    * (A0.card : ℝ)) ^ 2
                ≤ (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * density261 A (box261 Ns)
                    * (A.card : ℝ) ^ 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hdensA hnn1) hsq (by positivity)
                    (mul_nonneg hnn1 hnnμ)
              _ ≤ (midCount261 A : ℝ) := hterm
          have e1 : (((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11)))) ^ 2)
              = (2 : ℝ) ^ (-(2 * (j : ℝ) * (B * (d0 + 2) ^ 11))) := by
            rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          have e2 : (2 : ℝ) ^ (-((2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11) + d0))
              = (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (2 : ℝ) ^ (-d0)
                * (2 : ℝ) ^ (-(2 * (j : ℝ) * (B * (d0 + 2) ^ 11))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          have heq : (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (2 : ℝ) ^ (-d0) *
                (((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))))
                  * (A0.card : ℝ)) ^ 2
              = (2 : ℝ) ^ (-((2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11) + d0))
                * (A0.card : ℝ) ^ 2 := by
            rw [e2, mul_pow, e1]; ring
          have hexp : (2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11) + d0
              ≤ J407 B * (d0 + 2) ^ 12 := by
            have ha4 : d0 ≤ (d0 + 2) ^ 12 := by
              calc d0 ≤ d0 + 2 := by linarith
                _ = (d0 + 2) * 1 := by ring
                _ ≤ (d0 + 2) * (d0 + 2) ^ 11 :=
                    mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by linarith)
                _ = (d0 + 2) ^ 12 := by ring
            have ha2 : 2 * Cstep265 * d0 + 1 ≤ (2 * Cstep265 + 1) * (d0 + 2) := by
              have h1 : Cstep265 * d0 ≤ Cstep265 * (d0 + 2) :=
                mul_le_mul_of_nonneg_left (by linarith) Cstep265_nonneg
              have h2 : (2 * Cstep265 + 1) * (d0 + 2)
                  = 2 * (Cstep265 * (d0 + 2)) + (d0 + 2) := by ring
              rw [h2]; linarith
            have ha1 : (2 * (j : ℝ) + 1) ≤ 2 * Cstep265 * d0 + 1 := by linarith [hj]
            calc (2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11) + d0
                ≤ ((2 * Cstep265 + 1) * (d0 + 2)) * (B * (d0 + 2) ^ 11)
                    + (d0 + 2) ^ 12 := by
                  apply add_le_add _ ha4
                  exact mul_le_mul_of_nonneg_right (ha1.trans ha2)
                    (mul_nonneg hB (pow_nonneg (by linarith) 11))
              _ = J407 B * (d0 + 2) ^ 12 := by unfold J407; ring
          calc (2 : ℝ) ^ (-(J407 B * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2
              ≤ (2 : ℝ) ^ (-((2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11) + d0))
                  * (A0.card : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hexp))
                  (by positivity)
            _ = (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (2 : ℝ) ^ (-d0) *
                  (((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))))
                    * (A0.card : ℝ)) ^ 2 := heq.symm
            _ ≤ (midCount261 A : ℝ) := hprod
            _ ≤ (midCount261 A0 : ℝ) := hmid
        · -- Successor: all invariants persist at `j + 1`.
          have hmu'' : (1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)
              ≤ density261 Ts (box261 Ms) := by
            calc (1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)
                = (1 + 1 / 1024) * ((1 + 1 / 1024) ^ j * (2 : ℝ) ^ (-d0)) := by
                  rw [pow_succ]; ring
              _ ≤ density261 Ts (box261 Ms) :=
                  (mul_le_mul_of_nonneg_left hmu (by norm_num)).trans hgain
          refine Or.inr ⟨s, Ms, Ts, hTsub, hmu'', ?_, ?_, ?_, ?_⟩
          · -- Size: `2^(-(j+1)H) * |A0| ≤ |Ts|`.
            have heqsize : (2 : ℝ) ^ (-((((j + 1 : ℕ)) : ℝ) * (B * (d0 + 2) ^ 11)))
                = (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11))
                  * (2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; push_cast; ring
            calc (2 : ℝ) ^ (-((((j + 1 : ℕ)) : ℝ) * (B * (d0 + 2) ^ 11)))
                  * (A0.card : ℝ)
                = (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11))
                    * ((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11)))
                      * (A0.card : ℝ)) := by
                  rw [heqsize]; ring
              _ ≤ (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (A.card : ℝ) :=
                  mul_le_mul_of_nonneg_left hsize (Real.rpow_nonneg (by norm_num) _)
              _ ≤ (Ts.card : ℝ) := hsizes
          · -- Rank: `max(2,s) ≤ 2 + (j+1) * K * D^8`.
            calc ((max 2 s : ℕ) : ℝ)
                ≤ ((max 2 r : ℕ) : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 := hranks
              _ ≤ (2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8)
                    + (K63_278 : ℝ) * (d0 + 2) ^ 8 := by linarith [hrank]
              _ = 2 + (((j + 1 : ℕ)) : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 := by
                  push_cast; ring
          · -- Midpoint count monotonicity.
            have h1 : (midCount261 Ts : ℝ) ≤ (midCount261 A : ℝ) := by
              exact_mod_cast hmids
            exact h1.trans hmid
          · -- Step count: `μ_{j+1} ≤ 1` forces `j + 1 ≤ c * d0`.
            have hμle1 : density261 Ts (box261 Ms) ≤ 1 := density261_le_one hTsub
            have hgle : (1 + 1 / 1024) ^ (j + 1) ≤ (2 : ℝ) ^ d0 := by
              have he : ((1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)) * (2 : ℝ) ^ d0
                  = (1 + 1 / 1024) ^ (j + 1) := by
                have h2 : (2 : ℝ) ^ (-d0) * (2 : ℝ) ^ d0 = 1 := by
                  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
                calc ((1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)) * (2 : ℝ) ^ d0
                    = (1 + 1 / 1024) ^ (j + 1) * ((2 : ℝ) ^ (-d0) * (2 : ℝ) ^ d0) := by
                      ring
                  _ = (1 + 1 / 1024) ^ (j + 1) := by rw [h2, mul_one]
              calc (1 + 1 / 1024) ^ (j + 1)
                  = ((1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)) * (2 : ℝ) ^ d0 :=
                    he.symm
                _ ≤ 1 * (2 : ℝ) ^ d0 :=
                    mul_le_mul_of_nonneg_right (hmu''.trans hμle1)
                      (Real.rpow_nonneg (by norm_num) _)
                _ = (2 : ℝ) ^ d0 := by ring
            have hlog : (((j + 1 : ℕ)) : ℝ) * Real.log (1 + 1 / 1024)
                ≤ d0 * Real.log 2 := by
              have h := Real.log_le_log
                (pow_pos (by norm_num : (0 : ℝ) < 1 + 1 / 1024) _) hgle
              rwa [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
            exact steps_bound272 hlog

/-- **KM input modulo the uniform step**: `∃ C, 0 < C ∧ KMInput230le265 C`
from `UniformStep407 B` (any `B ≥ 0`), with `C = C407 B`. Instantiates
`iter407` at `j = ⌊c * d0⌋₊ + 1` against the initial rank-1 config
`initA0265 T ⊆ [0, M+1]`, then converts `D = d0 + 2 ≤ 3 * logb₂(2M/|T|)`
into the `exp(-C * ℓ^12)` form. -/
theorem kmInput_uncond407 {B : ℝ} (hB : 0 ≤ B) (Hstep : UniformStep407 B) :
    ∃ C : ℝ, 0 < C ∧ KMInput230le265 C := by
  refine ⟨C407 B, C407_pos hB, ?_⟩
  intro M T hsub hpos hle
  have hcardpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hpos
  have hM1 : 1 ≤ M := lt_of_lt_of_le hpos hle
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hcardleR : (T.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set d0 : ℝ := Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)) with hd0def
  have hratio1 : (1 : ℝ) ≤ ((M : ℝ) + 1) / (T.card : ℝ) := by
    rw [one_le_div hcardpos]; linarith
  have hd0nn : 0 ≤ d0 := by
    rw [hd0def]; exact Real.logb_nonneg (by norm_num) hratio1
  have hratiopos : (0 : ℝ) < ((M : ℝ) + 1) / (T.card : ℝ) :=
    div_pos (by linarith) hcardpos
  have h2d0 : (2 : ℝ) ^ (-d0) = (T.card : ℝ) / ((M : ℝ) + 1) := by
    have hpow : (2 : ℝ) ^ d0 = ((M : ℝ) + 1) / (T.card : ℝ) := by
      rw [hd0def]; exact Real.rpow_logb (by norm_num) (by norm_num) hratiopos
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hpow, inv_div]
  have hboxcard : ((box261 (fun _ : Fin 1 => M + 1)).card : ℝ) = (M : ℝ) + 1 := by
    simp [card_box261]
  have hdens0 : (2 : ℝ) ^ (-d0)
      ≤ density261 (initA0265 T) (box261 (fun _ : Fin 1 => M + 1)) := by
    have heq : density261 (initA0265 T) (box261 (fun _ : Fin 1 => M + 1))
        = (2 : ℝ) ^ (-d0) := by
      unfold density261
      rw [initA0265_card, hboxcard, h2d0]
    exact heq.ge
  have hbound := iter407 hB hd0nn Hstep (initA0265_subset hsub) hdens0
    (by rw [show max 2 1 = 2 from by decide]; norm_num) (⌊Cstep265 * d0⌋₊ + 1)
  have hbound' : (2 : ℝ) ^ (-(J407 B * (d0 + 2) ^ 12)) * (T.card : ℝ) ^ 2
      ≤ midRepInt T := by
    rcases hbound with hb | ⟨r, Ns, A, hsubA, hmuA, hsizeA, hrankA, hmidA, hjA⟩
    · rwa [initA0265_card, initA0265_midCount] at hb
    · exfalso
      have hlt : Cstep265 * d0 < (((⌊Cstep265 * d0⌋₊ + 1 : ℕ)) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one _
      linarith
  set ℓ2 : ℝ := Real.logb 2 (2 * (M : ℝ) / (T.card : ℝ)) with hℓ2def
  have hargpos : (0 : ℝ) < 2 * (M : ℝ) / (T.card : ℝ) :=
    div_pos (by linarith) hcardpos
  have hd0le : d0 ≤ ℓ2 := by
    rw [hd0def, hℓ2def]
    have hle2 : ((M : ℝ) + 1) / (T.card : ℝ) ≤ 2 * (M : ℝ) / (T.card : ℝ) := by
      gcongr
      linarith
    exact (Real.logb_le_logb (by norm_num) hratiopos hargpos).mpr hle2
  have hℓ2ge1 : (1 : ℝ) ≤ ℓ2 := by
    rw [hℓ2def]
    have h2le : (2 : ℝ) ≤ 2 * (M : ℝ) / (T.card : ℝ) := by
      rw [le_div_iff₀ hcardpos]; linarith
    have hlogb22 : Real.logb 2 (2 : ℝ) = 1 := by
      show Real.log 2 / Real.log 2 = 1
      exact div_self hln2.ne'
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) hargpos).mpr h2le
    rwa [hlogb22] at h
  have hDle : d0 + 2 ≤ 3 * ℓ2 := by linarith
  have hℓeq : Real.log (2 * (M : ℝ) / (T.card : ℝ)) = ℓ2 * Real.log 2 := by
    rw [hℓ2def]
    show Real.log (2 * (M : ℝ) / (T.card : ℝ))
        = (Real.log (2 * (M : ℝ) / (T.card : ℝ)) / Real.log 2) * Real.log 2
    exact (div_mul_cancel₀ _ hln2.ne').symm
  have hpow12 : (d0 + 2) ^ 12 ≤ (3 * ℓ2) ^ 12 :=
    pow_le_pow_left₀ (by linarith) hDle 12
  have hJnn : (0 : ℝ) ≤ J407 B := (J407_pos hB).le
  have hkey : J407 B * (d0 + 2) ^ 12 * Real.log 2
      ≤ C407 B * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12 := by
    have step1 : J407 B * (d0 + 2) ^ 12 * Real.log 2
        ≤ J407 B * (3 * ℓ2) ^ 12 * Real.log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow12 hJnn) hln2.le
    have step2 : J407 B * (3 * ℓ2) ^ 12 * Real.log 2
        = C407 B * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12 := by
      have e3 : (3 : ℝ) * ℓ2 = (3 / Real.log 2) * (ℓ2 * Real.log 2) := by
        rw [div_mul_eq_mul_div, eq_div_iff hln2.ne']; ring
      calc J407 B * (3 * ℓ2) ^ 12 * Real.log 2
          = Real.log 2 * J407 B * ((3 / Real.log 2) * (ℓ2 * Real.log 2)) ^ 12 := by
            rw [e3]; ring
        _ = Real.log 2 * J407 B * (3 / Real.log 2) ^ 12 * (ℓ2 * Real.log 2) ^ 12 := by
            rw [mul_pow]; ring
        _ = C407 B * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12 := by
            rw [hℓeq]; unfold C407; ring
    rwa [step2] at step1
  calc (T.card : ℝ) ^ 2
        * Real.exp (-(C407 B * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
      ≤ (T.card : ℝ) ^ 2 * (2 : ℝ) ^ (-(J407 B * (d0 + 2) ^ 12)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have e : (2 : ℝ) ^ (-(J407 B * (d0 + 2) ^ 12))
            = Real.exp (-(J407 B * (d0 + 2) ^ 12 * Real.log 2)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        rw [e]
        apply Real.exp_le_exp.mpr
        linarith [hkey]
    _ = (2 : ℝ) ^ (-(J407 B * (d0 + 2) ^ 12)) * (T.card : ℝ) ^ 2 := by ring
    _ ≤ midRepInt T := hbound'

end Erdos787Analytic.Sub410Iteration

#print axioms Erdos787Analytic.Sub410Iteration.kmInput_uncond407
