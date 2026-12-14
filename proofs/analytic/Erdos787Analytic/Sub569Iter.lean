import Erdos787Analytic.Sub569Orbit
import Erdos787Analytic.Sub569Terminal
import Erdos787Analytic.Sub437Scaled435
import Erdos787Analytic.TuranConflict

/-! Iter569 — iteration termination and eventual Config for the Erdős #787
    569 route, CONDITIONAL on the one-step interface `StepHyp569`.

    `StepHyp569` is the exact interface that Step569's `one_step569` (being
    proved in parallel in scratch) is designed to discharge: Found, or a
    translated successor with density factor `≥ 1 + 1/(100000*d0569 k)`,
    log-radius loss `≤ 10^6*k*H569 k`, and Cover advance with
    `seeds.card + ceil(DeltaMax569 k)`.  This file does NOT prove the
    one-step estimate; it proves that the iteration terminates (density
    cannot grow geometrically past 1), hence Found propagates back to the
    initial set, hence eventual `Sub437Scaled435.Config`, hence the
    endpoint.  The main agent wires `StepHyp569` to Step569 and the
    `hlogα` hypothesis to Num569.

    Built on (unchanged originals): RootOrbit569 (Cover/start/advance),
    RootTerminal569 (Found/pull), LocalConfigurationSet.initial in
    UyarLocal569 (Erdos787Beker, Ali Uyar PR 67851 extract — see HANDOFF.md
    provenance), and Sub437Scaled435.Config/endpoint. -/

set_option maxRecDepth 8192

namespace RootIter569
open Erdos787Beker

/-- `H569 k = 1 + log (2k)`, the common log budget scale. -/
noncomputable def H569 (k : ℕ) : ℝ := 1 + Real.log (2 * (k : ℝ))

/-- `L569 k = 4000 * H569 k`, the log-density budget. -/
noncomputable def L569 (k : ℕ) : ℝ := 4000 * H569 k

/-- `d0569 k = 9216 * k^2`, the base density scale. -/
noncomputable def d0569 (k : ℕ) : ℝ := 9216 * (k : ℝ) ^ 2

/-- `DeltaMax569 k = 10^62 * k^8 * H^6`, the per-step seed budget. -/
noncomputable def DeltaMax569 (k : ℕ) : ℝ := 10 ^ 62 * (k : ℝ) ^ 8 * (H569 k) ^ 6

/-- The one-step interface (to be discharged by Step569.one_step569). -/
def StepHyp569 : Prop :=
  ∀ (N : ℕ) [NeZero N] (hOdd : Odd N) (k : ℕ), 9216 ≤ k →
    ∀ (s : LocalConfigurationSet (ZMod N)) (t : ℕ)
      (seeds : Finset (AddCharacter (ZMod N))),
      RootOrbit569.Cover (frequencyPerm (BohrSet.doublingEquiv N hOdd)) t seeds
        s.ambient.frequencies →
      1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4) ≤ s.density →
      (t : ℝ) ≤ 10 ^ 13 * (k : ℝ) ^ 2 * H569 k + 1 →
      (seeds.card : ℝ) ≤ 10 ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7 →
      -Real.log (s.radius : ℝ) ≤ 10 ^ 20 * (k : ℝ) ^ 3 * (H569 k) ^ 2 →
      Erdos787Analytic.oneThirteenthThreshold (10 ^ 110) k ≤ (N : ℝ) →
      RootTerminal569.Found k s.points ∨
        ∃ t' : LocalConfigurationSet (ZMod N),
          (∃ a, ∀ z ∈ t'.points, z + a ∈ s.points) ∧
          (1 + 1 / (100000 * d0569 k)) * s.density ≤ t'.density ∧
          -Real.log (t'.radius : ℝ) ≤
            -Real.log (s.radius : ℝ) + 10 ^ 6 * (k : ℝ) * H569 k ∧
          ∃ seeds', seeds'.card ≤ seeds.card + Nat.ceil (DeltaMax569 k) ∧
            RootOrbit569.Cover (frequencyPerm (BohrSet.doublingEquiv N hOdd))
              (t + 1) seeds' t'.ambient.frequencies

theorem one_le_H569 {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ H569 k := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h : (0 : ℝ) ≤ Real.log (2 * (k : ℝ)) :=
    Real.log_nonneg (by linarith)
  unfold H569
  linarith

theorem Dd_pos569 {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℝ) < Erdos787Analytic.Sub69MdblBound.Dd k :=
  lt_of_lt_of_le zero_lt_one (Erdos787Analytic.Sub69MdblBound.one_le_Dd hk)

theorem alphaDd_pos569 {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℝ) < 1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4) :=
  div_pos one_pos (mul_pos (by norm_num) (pow_pos (Dd_pos569 hk) 4))

theorem log_one_add_ge_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    δ / 2 ≤ Real.log (1 + δ) := by
  have h2 : δ / (1 + δ) ≤ Real.log (1 + δ) := by
    have h := Real.log_le_sub_one_of_pos (x := (1 + δ)⁻¹) (by positivity)
    rw [Real.log_inv] at h
    have heq : (1 + δ)⁻¹ - 1 = -(δ / (1 + δ)) := by field_simp; ring
    rw [heq] at h
    linarith
  refine le_trans ?_ h2
  exact div_le_div_of_nonneg_left hδ0.le (by linarith) (by linarith)

/-- Pure-real step bound: geometric density growth `(1+δ)^T * α ≤ 1`
    forces `T ≤ (2/δ) * log α⁻¹`, using `log(1+δ) ≥ δ/2` for `δ ≤ 1`. -/
theorem steps_le_of_density_growth {δ α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hα0 : 0 < α) {T : ℕ} (h : (1 + δ) ^ T * α ≤ 1) :
    (T : ℝ) ≤ (2 / δ) * Real.log α⁻¹ := by
  have hlog : δ / 2 ≤ Real.log (1 + δ) := log_one_add_ge_half hδ0 hδ1
  have hpos : (0 : ℝ) < (1 + δ) ^ T * α :=
    mul_pos (pow_pos (by linarith) T) hα0
  have hle : Real.log ((1 + δ) ^ T * α) ≤ 0 := by
    have h' := Real.log_le_log hpos h
    simpa using h'
  rw [Real.log_mul (pow_pos (by linarith) T).ne' hα0.ne', Real.log_pow] at hle
  have hgoal : (T : ℝ) * (δ / 2) ≤ Real.log α⁻¹ := by
    rw [Real.log_inv]
    have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) T)
    linarith
  have hδne : δ ≠ 0 := hδ0.ne'
  calc (T : ℝ) = (2 / δ) * ((T : ℝ) * (δ / 2)) := by field_simp
    _ ≤ (2 / δ) * Real.log α⁻¹ :=
        mul_le_mul_of_nonneg_left hgoal (div_nonneg (by norm_num) hδ0.le)

/-- Alias with the `α ≤ 1` hypothesis included (unused in the proof). -/
theorem density_steps_bound {δ α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {T : ℕ} (h : (1 + δ) ^ T * α ≤ 1) :
    (T : ℝ) ≤ (2 / δ) * Real.log α⁻¹ :=
  steps_le_of_density_growth hδ0 hδ1 hα0 h

theorem d0569_pos {k : ℕ} (hk : 0 < k) : (0 : ℝ) < d0569 k := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  show (0 : ℝ) < 9216 * (k : ℝ) ^ 2
  exact mul_pos (by norm_num) (pow_pos hkR 2)

theorem delta569_pos {k : ℕ} (hk : 0 < k) :
    (0 : ℝ) < 1 / (100000 * d0569 k) :=
  div_pos one_pos (mul_pos (by norm_num) (d0569_pos hk))

theorem delta569_le_one {k : ℕ} (hk : 9216 ≤ k) :
    1 / (100000 * d0569 k) ≤ 1 := by
  have hkR : (9216 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 100000 * d0569 k :=
    mul_pos (by norm_num) (d0569_pos (by omega))
  rw [div_le_one hpos]
  show (1 : ℝ) ≤ 100000 * (9216 * (k : ℝ) ^ 2)
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  nlinarith

theorem two_div_delta569 {k : ℕ} (hk : 0 < k) :
    2 / (1 / (100000 * d0569 k)) = 200000 * d0569 k := by
  have hne : (100000 * d0569 k) ≠ 0 :=
    (mul_pos (by norm_num) (d0569_pos hk)).ne'
  have h : 2 / (1 / (100000 * d0569 k)) = 2 * (100000 * d0569 k) := by
    field_simp
  rw [h]; ring

/-- `(2/δ) * L569 k ≤ 10^13 * k^2 * H569 k`:
    `2/δ = 200000 * 9216 * k^2`, `L569 = 4000 H`, product `7.3728e12 k^2 H`. -/
theorem numeric569 {k : ℕ} (hk : 9216 ≤ k) :
    (2 / (1 / (100000 * d0569 k))) * L569 k ≤ 10 ^ 13 * (k : ℝ) ^ 2 * H569 k := by
  have hH : (1 : ℝ) ≤ H569 k := one_le_H569 (by omega)
  have hnn : (0 : ℝ) ≤ (k : ℝ) ^ 2 * H569 k :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg k) 2) (by linarith)
  rw [two_div_delta569 (by omega)]
  calc (200000 * d0569 k) * L569 k
      = 7372800000000 * ((k : ℝ) ^ 2 * H569 k) := by
        show (200000 * (9216 * (k : ℝ) ^ 2)) * (4000 * H569 k) = _
        ring
    _ ≤ 10 ^ 13 * ((k : ℝ) ^ 2 * H569 k) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnn
    _ = 10 ^ 13 * (k : ℝ) ^ 2 * H569 k := by ring

/-- From geometric growth past `α0` with `log α0⁻¹ ≤ L569 k`, the step
    count is at most `10^13 * k^2 * H569 k`. -/
theorem t_le_stepcap569 {k : ℕ} (hk : 9216 ≤ k) {α0 : ℝ} (hα0 : 0 < α0)
    (hlog : Real.log α0⁻¹ ≤ L569 k) {t : ℕ}
    (h : (1 + 1 / (100000 * d0569 k)) ^ t * α0 ≤ 1) :
    (t : ℝ) ≤ 10 ^ 13 * (k : ℝ) ^ 2 * H569 k := by
  have hδpos := delta569_pos (k := k) (by omega)
  exact (steps_le_of_density_growth hδpos (delta569_le_one hk) hα0 h).trans
    ((mul_le_mul_of_nonneg_left hlog
      (div_nonneg (by norm_num) hδpos.le)).trans (numeric569 hk))

theorem one_le_DeltaMax569 {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ DeltaMax569 k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hH : (1 : ℝ) ≤ H569 k := one_le_H569 hk
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have h2 : (1 : ℝ) ≤ (H569 k) ^ 6 := one_le_pow₀ hH
  have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ 62 := one_le_pow₀ (by norm_num)
  show (1 : ℝ) ≤ 10 ^ 62 * (k : ℝ) ^ 8 * (H569 k) ^ 6
  calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
    _ ≤ 10 ^ 62 * (k : ℝ) ^ 8 * (H569 k) ^ 6 :=
        mul_le_mul (mul_le_mul h10 h1 zero_le_one (le_trans zero_le_one h10))
          h2 zero_le_one (by positivity)

theorem ceil_DeltaMax569_le {k : ℕ} (hk : 1 ≤ k) :
    ((Nat.ceil (DeltaMax569 k) : ℕ) : ℝ) ≤ 2 * DeltaMax569 k := by
  have h1 : (1 : ℝ) ≤ DeltaMax569 k := one_le_DeltaMax569 hk
  have h0 : (0 : ℝ) ≤ DeltaMax569 k := by linarith
  exact le_trans (Nat.ceil_lt_add_one h0).le (by linarith)

/-- Seeds after `t` steps: `1 + t * ceil(DeltaMax) ≤ 10^80 k^10 H^7`
    whenever `t ≤ 10^13 k^2 H` (`2 * 10^75 k^10 H^7 + 1 ≤ 10^80 k^10 H^7`). -/
theorem seeds_bound569 {k : ℕ} (hk : 9216 ≤ k) {t : ℕ}
    (ht : (t : ℝ) ≤ 10 ^ 13 * (k : ℝ) ^ 2 * H569 k) {c : ℕ}
    (hc : c ≤ 1 + t * Nat.ceil (DeltaMax569 k)) :
    (c : ℝ) ≤ 10 ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7 := by
  have hk1 : 1 ≤ k := by omega
  have hH : (1 : ℝ) ≤ H569 k := one_le_H569 hk1
  have hceil : ((Nat.ceil (DeltaMax569 k) : ℕ) : ℝ) ≤ 2 * DeltaMax569 k :=
    ceil_DeltaMax569_le hk1
  have hΔnn : (0 : ℝ) ≤ 2 * DeltaMax569 k := by
    have := one_le_DeltaMax569 hk1; linarith
  have hcR : (c : ℝ) ≤ 1 + (t : ℝ) * ((Nat.ceil (DeltaMax569 k) : ℕ) : ℝ) := by
    have hc0 : ((c : ℕ) : ℝ) ≤ ((1 + t * Nat.ceil (DeltaMax569 k) : ℕ) : ℝ) := by
      exact_mod_cast hc
    push_cast at hc0
    exact hc0
  have hX : (1 : ℝ) ≤ (k : ℝ) ^ 10 * (H569 k) ^ 7 := by
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (k : ℝ) ^ 10 * (H569 k) ^ 7 :=
          mul_le_mul (one_le_pow₀ hk1R) (one_le_pow₀ hH) zero_le_one
            (le_trans zero_le_one (one_le_pow₀ hk1R))
  calc (c : ℝ) ≤ 1 + (t : ℝ) * ((Nat.ceil (DeltaMax569 k) : ℕ) : ℝ) := hcR
    _ ≤ 1 + (t : ℝ) * (2 * DeltaMax569 k) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg t)) 1
    _ ≤ 1 + (10 ^ 13 * (k : ℝ) ^ 2 * H569 k) * (2 * DeltaMax569 k) :=
        add_le_add_right (mul_le_mul_of_nonneg_right ht hΔnn) 1
    _ = 1 + 2 * 10 ^ 75 * ((k : ℝ) ^ 10 * (H569 k) ^ 7) := by
        unfold DeltaMax569; ring
    _ ≤ 10 ^ 80 * ((k : ℝ) ^ 10 * (H569 k) ^ 7) := by nlinarith [hX]
    _ = 10 ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7 := by ring

/-- Radius after `t` steps: `t * 10^6 k H ≤ 10^19 k^3 H^2 ≤ 10^20 k^3 H^2`. -/
theorem radius_bound569 {k : ℕ} (hk : 9216 ≤ k) {t : ℕ}
    (ht : (t : ℝ) ≤ 10 ^ 13 * (k : ℝ) ^ 2 * H569 k) {r : ℝ}
    (hr : r ≤ (t : ℝ) * (10 ^ 6 * (k : ℝ) * H569 k)) :
    r ≤ 10 ^ 20 * (k : ℝ) ^ 3 * (H569 k) ^ 2 := by
  have hH : (1 : ℝ) ≤ H569 k := one_le_H569 (by omega)
  have hnn : (0 : ℝ) ≤ (k : ℝ) ^ 3 * (H569 k) ^ 2 :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg k) 3) (pow_nonneg (by linarith) 2)
  have hfac : (0 : ℝ) ≤ 10 ^ 6 * (k : ℝ) * H569 k := by
    apply mul_nonneg _ (by linarith)
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg k)
  calc r ≤ (t : ℝ) * (10 ^ 6 * (k : ℝ) * H569 k) := hr
    _ ≤ (10 ^ 13 * (k : ℝ) ^ 2 * H569 k) * (10 ^ 6 * (k : ℝ) * H569 k) :=
        mul_le_mul_of_nonneg_right ht hfac
    _ = 10 ^ 19 * ((k : ℝ) ^ 3 * (H569 k) ^ 2) := by ring
    _ ≤ 10 ^ 20 * ((k : ℝ) ^ 3 * (H569 k) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnn
    _ = 10 ^ 20 * (k : ℝ) ^ 3 * (H569 k) ^ 2 := by ring

theorem initial_points569 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hS : S.Nonempty) :
    (LocalConfigurationSet.initial S hS).points = S := rfl

theorem initial_radius569 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hS : S.Nonempty) :
    (LocalConfigurationSet.initial S hS).radius = 1 := rfl

theorem initial_frequencies569 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hS : S.Nonempty) :
    (LocalConfigurationSet.initial S hS).ambient.frequencies = {0} := rfl

theorem initial_carrier569 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hS : S.Nonempty) :
    (LocalConfigurationSet.initial S hS).ambient.carrier = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  rw [BohrSet.mem_carrier]
  intro f hf
  change f ∈ ({0} : Finset (AddCharacter (ZMod N))) at hf
  simp at hf
  subst hf
  simp

theorem initial_density569 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hS : S.Nonempty) :
    (LocalConfigurationSet.initial S hS).density = (S.card : ℝ) / (N : ℝ) := by
  simp only [LocalConfigurationSet.density]
  show (S.card : ℝ) /
      (((LocalConfigurationSet.initial S hS).ambient.carrier).card : ℝ) = _
  rw [initial_carrier569]
  simp [ZMod.card]

theorem initial_spec569 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hS : S.Nonempty) :
    (LocalConfigurationSet.initial S hS).points = S ∧
    (LocalConfigurationSet.initial S hS).radius = 1 ∧
    (LocalConfigurationSet.initial S hS).density = (S.card : ℝ) / (N : ℝ) ∧
    (LocalConfigurationSet.initial S hS).ambient.frequencies = {0} ∧
    (LocalConfigurationSet.initial S hS).ambient.carrier = Finset.univ :=
  ⟨initial_points569 S hS, initial_radius569 S hS, initial_density569 S hS,
   initial_frequencies569 S hS, initial_carrier569 S hS⟩

theorem initial_cover569 {N : ℕ} [NeZero N]
    (P : Equiv.Perm (AddCharacter (ZMod N))) (S : Finset (ZMod N))
    (hS : S.Nonempty) :
    RootOrbit569.Cover P 0 (LocalConfigurationSet.initial S hS).ambient.frequencies
      (LocalConfigurationSet.initial S hS).ambient.frequencies :=
  RootOrbit569.start P _

theorem nonempty_of_scard569 {k N : ℕ} [NeZero N] (hk : 1 ≤ k)
    (S : Finset (ZMod N))
    (h : (1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4)) * (N : ℝ) ≤
      (S.card : ℝ)) :
    S.Nonempty := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hpos : (0 : ℝ) < (S.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (alphaDd_pos569 hk) hN) h
  exact Finset.card_pos.mp (by exact_mod_cast hpos)

theorem initial_density_ge569 {k N : ℕ} [NeZero N] (hk : 1 ≤ k)
    (S : Finset (ZMod N)) (hS : S.Nonempty)
    (hScard : (1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4)) * (N : ℝ) ≤
      (S.card : ℝ)) :
    1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4) ≤
      (LocalConfigurationSet.initial S hS).density := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  rw [initial_density569, le_div_iff₀ hN]
  exact hScard

/-- `log (s0.density)⁻¹ ≤ L569 k` from the Num569-style hypothesis on the
    Dd threshold density. -/
theorem log_density_initial569 {k N : ℕ} [NeZero N] (hk : 9216 ≤ k)
    (hlogα : Real.log
      ((1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4))⁻¹) ≤ L569 k)
    (S : Finset (ZMod N)) (hS : S.Nonempty)
    (hScard : (1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4)) * (N : ℝ) ≤
      (S.card : ℝ)) :
    Real.log ((LocalConfigurationSet.initial S hS).density)⁻¹ ≤ L569 k := by
  have hge := initial_density_ge569 (show 1 ≤ k by omega) S hS hScard
  exact (Real.log_le_log
    (inv_pos.mpr (LocalConfigurationSet.initial S hS).density_pos)
    (inv_anti₀ (alphaDd_pos569 (show 1 ≤ k by omega)) hge)).trans hlogα

/-- The iteration itself: assuming `¬ Found k S` and `StepHyp569`, states
    exist at every step `t`, with geometric density growth, radius loss
    `≤ t * 10^6 k H`, and seed count `≤ 1 + t * ceil(DeltaMax569 k)`.
    All step-precondition bounds are re-derived at each stage from the
    growth invariant (via `t_le_stepcap569`, `seeds_bound569`,
    `radius_bound569`), so there is no circularity. -/
theorem iterate569 (hstep : StepHyp569) {k : ℕ} (hk : 9216 ≤ k)
    (hlogα : Real.log
      ((1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4))⁻¹) ≤ L569 k)
    (N : ℕ) [NeZero N] (hOdd : Odd N) (S : Finset (ZMod N)) (hS : S.Nonempty)
    (hScard : (1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4)) * (N : ℝ) ≤
      (S.card : ℝ))
    (hNthr : Erdos787Analytic.oneThirteenthThreshold (10 ^ 110) k ≤ (N : ℝ))
    (hnf : ¬ RootTerminal569.Found k S) (t : ℕ) :
    ∃ s : LocalConfigurationSet (ZMod N),
      ∃ seeds : Finset (AddCharacter (ZMod N)),
        RootOrbit569.Cover (frequencyPerm (BohrSet.doublingEquiv N hOdd)) t seeds
          s.ambient.frequencies ∧
        (∃ b, ∀ z ∈ s.points, z + b ∈ S) ∧
        (1 + 1 / (100000 * d0569 k)) ^ t *
            (LocalConfigurationSet.initial S hS).density ≤ s.density ∧
        -Real.log (s.radius : ℝ) ≤ (t : ℝ) * (10 ^ 6 * (k : ℝ) * H569 k) ∧
        seeds.card ≤ 1 + t * Nat.ceil (DeltaMax569 k) := by
  set s0 := LocalConfigurationSet.initial S hS with hs0def
  set P := frequencyPerm (BohrSet.doublingEquiv N hOdd) with hPdef
  have hk1 : 1 ≤ k := by omega
  have hδpos : (0 : ℝ) < 1 / (100000 * d0569 k) := delta569_pos (by omega)
  have hα0pos : (0 : ℝ) < s0.density := s0.density_pos
  have hαDd_le : 1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4) ≤
      s0.density :=
    initial_density_ge569 hk1 S hS hScard
  have hlogα0 : Real.log s0.density⁻¹ ≤ L569 k :=
    log_density_initial569 hk hlogα S hS hScard
  have hs0p : s0.points = S := initial_points569 S hS
  have hs0r : s0.radius = 1 := initial_radius569 S hS
  have hs0f : s0.ambient.frequencies = {0} := initial_frequencies569 S hS
  induction t with
  | zero =>
    refine ⟨s0, s0.ambient.frequencies, RootOrbit569.start P _, ⟨0, ?_⟩, ?_, ?_, ?_⟩
    · intro z hz
      rw [hs0p] at hz
      simpa using hz
    · simp
    · simp [hs0r]
    · simp [hs0f]
  | succ t ih =>
    obtain ⟨s, seeds, hcov, ⟨b, hb⟩, hgrow, hrad, hseeds⟩ := ih
    have htbound : (t : ℝ) ≤ 10 ^ 13 * (k : ℝ) ^ 2 * H569 k :=
      t_le_stepcap569 hk hα0pos hlogα0 (hgrow.trans s.density_le_one)
    have hdensfloor : 1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4) ≤
        s.density := by
      have hpow1 : (1 : ℝ) ≤ (1 + 1 / (100000 * d0569 k)) ^ t :=
        one_le_pow₀ (by linarith)
      exact hαDd_le.trans
        ((le_mul_of_one_le_left hα0pos.le hpow1).trans hgrow)
    have hseedsR : (seeds.card : ℝ) ≤ 10 ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7 :=
      seeds_bound569 hk htbound hseeds
    have hradiusR : -Real.log (s.radius : ℝ) ≤
        10 ^ 20 * (k : ℝ) ^ 3 * (H569 k) ^ 2 :=
      radius_bound569 hk htbound hrad
    rcases hstep N hOdd k hk s t seeds hcov hdensfloor (by linarith)
        hseedsR hradiusR hNthr with
      hfound | ⟨s', ⟨a, ha⟩, hgrows', hrad', ⟨seeds', hcard', hcov'⟩⟩
    · exfalso
      exact hnf (RootTerminal569.pull hb hfound)
    · refine ⟨s', seeds', hcov', ⟨a + b, ?_⟩, ?_, ?_, ?_⟩
      · intro z hz
        rw [← add_assoc]
        exact hb _ (ha z hz)
      · have h1 : (1 + 1 / (100000 * d0569 k)) ^ (t + 1) * s0.density =
            (1 + 1 / (100000 * d0569 k)) *
              ((1 + 1 / (100000 * d0569 k)) ^ t * s0.density) := by
          rw [pow_succ]; ring
        rw [h1]
        exact (mul_le_mul_of_nonneg_left hgrow (by linarith)).trans hgrows'
      · have heq : ((t + 1 : ℕ) : ℝ) * (10 ^ 6 * (k : ℝ) * H569 k) =
            (t : ℝ) * (10 ^ 6 * (k : ℝ) * H569 k) +
              (10 ^ 6 * (k : ℝ) * H569 k) := by
          push_cast; ring
        rw [heq]
        refine hrad'.trans ?_
        linarith [hrad]
      · have heq : 1 + (t + 1) * Nat.ceil (DeltaMax569 k) =
            (1 + t * Nat.ceil (DeltaMax569 k)) + Nat.ceil (DeltaMax569 k) := by
          ring
        rw [heq]
        omega

/-- Termination contrapositive: geometric growth at the (existing) step
    `T > (2/δ) * L569 k` contradicts `s.density ≤ 1`, so `Found k S`. -/
theorem config_of_step569 (hstep : StepHyp569) {k : ℕ} (hk : 9216 ≤ k)
    (hlogα : Real.log
      ((1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4))⁻¹) ≤ L569 k)
    (N : ℕ) [NeZero N] (hOdd : Odd N) (S : Finset (ZMod N))
    (hScard : (1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4)) * (N : ℝ) ≤
      (S.card : ℝ))
    (hNthr : Erdos787Analytic.oneThirteenthThreshold (10 ^ 110) k ≤ (N : ℝ)) :
    RootTerminal569.Found k S := by
  by_cases hF : RootTerminal569.Found k S
  · exact hF
  · exfalso
    have hS : S.Nonempty := nonempty_of_scard569 (by omega) S hScard
    have hlogα0 : Real.log ((LocalConfigurationSet.initial S hS).density)⁻¹ ≤
        L569 k :=
      log_density_initial569 hk hlogα S hS hScard
    have hαpos : (0 : ℝ) < (LocalConfigurationSet.initial S hS).density :=
      (LocalConfigurationSet.initial S hS).density_pos
    have hδpos : (0 : ℝ) < 1 / (100000 * d0569 k) := delta569_pos (by omega)
    obtain ⟨T, hT⟩ := exists_nat_gt
      ((2 / (1 / (100000 * d0569 k))) * L569 k)
    obtain ⟨s, _seeds, _hcov, _htrans, hgrow, _hrad, _hseeds⟩ :=
      iterate569 hstep hk hlogα N hOdd S hS hScard hNthr hF T
    have hle1 : (1 + 1 / (100000 * d0569 k)) ^ T *
        (LocalConfigurationSet.initial S hS).density ≤ 1 :=
      hgrow.trans s.density_le_one
    have hsteps : (T : ℝ) ≤ (2 / (1 / (100000 * d0569 k))) *
        Real.log ((LocalConfigurationSet.initial S hS).density)⁻¹ :=
      steps_le_of_density_growth hδpos (delta569_le_one hk) hαpos hle1
    have h2 : (2 / (1 / (100000 * d0569 k))) *
        Real.log ((LocalConfigurationSet.initial S hS).density)⁻¹ ≤
        (2 / (1 / (100000 * d0569 k))) * L569 k :=
      mul_le_mul_of_nonneg_left hlogα0 (div_nonneg (by norm_num) hδpos.le)
    linarith

/-- Eventual Config at `C = 10^110`, `k₀ = 9216`, conditional on
    `StepHyp569` and the Num569 log bound. -/
theorem config_eventual569 (hstep : StepHyp569)
    (hlogα : ∀ k : ℕ, 9216 ≤ k →
      Real.log ((1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4))⁻¹) ≤
        L569 k) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      Erdos787Analytic.Sub437Scaled435.Config C k := by
  refine ⟨10 ^ 110, by positivity, 9216, ?_⟩
  intro k hk
  intro N instN hOdd S hScard hNthr
  haveI := instN
  show RootTerminal569.Found k S
  exact config_of_step569 hstep hk (hlogα k hk) N hOdd S hScard hNthr

/-- Endpoint, by applying `Sub437Scaled435.endpoint` to
    `config_eventual569`.  Conclusion copied exactly from
    Sub437Scaled435.lean lines 529–536. -/
theorem endpoint569 (hstep : StepHyp569)
    (hlogα : ∀ k : ℕ, 9216 ≤ k →
      Real.log ((1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4))⁻¹) ≤
        L569 k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) ∧
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) :=
  Erdos787Analytic.Sub437Scaled435.endpoint (config_eventual569 hstep hlogα)

#print axioms steps_le_of_density_growth
#print axioms iterate569
#print axioms config_of_step569
#print axioms config_eventual569
#print axioms endpoint569

end RootIter569
