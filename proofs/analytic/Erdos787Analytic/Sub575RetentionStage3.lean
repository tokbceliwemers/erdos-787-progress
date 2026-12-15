import Erdos787Analytic.Sub573Retention
import Erdos787Analytic.Sub574RetentionStage2

/-!
# R7-E — Retention Stage 3: discharge of the Stage-2 interfaces G1, G3, G5

Scratch file in `experiments/next-2026-12-15/round7-retention3/`; imports the
canonical oleans `Sub573Retention` (Stage-1 interfaces) and
`Sub574RetentionStage2` (Stage-2 branches + Fourier tail), which transitively
bring in `Sub572W2W3` (`psiAt`, `tripleAt`, `energy`, `capacityW`) and
`Sub571W1` (`convAt`, `alphaMid`).  No canonical file is edited.
No `sorry`/`admit`/`native_decide` anywhere in this file.

Contents, by goal (see `FORMALIZE-STAGE3.md` for the per-goal status table):

* **G3** (`§G3 transfer`): `ℤ → ZMod M` cast injectivity on intervals of
  length `< M` (and on sum-ranges of length `< M`), midpoint preservation
  (both directions, plus the odd-`M` `zmodMid` form), energy/triple/`psiAt`
  preservation under the pushforward probability `pushProb` along an
  injective cast with injective cast on sums, and `alphaMid` preservation
  under cast (independent sets correspond both ways).  The hypothesis
  `M > R₀ + 2R_t` of LOWD-CLOSE §5.2 is used in the form
  `2·(hi - lo) < M` for the sum-range (the sharp hypothesis; see the
  notes in `FORMALIZE-STAGE3.md` on why injectivity on `F` alone does not
  suffice for the convolution conditions).
* **G5** (`§G5 hull`): the analytic `(★)` chain of LOWD-CLOSE §5.3–5.4 with
  the explicit constants `d ≤ 128·D₀²·Δ_A`, `L ≤ 2048π·D₀³·Δ_A + 2`,
  `log Λ ≤ d·log L + log t + t·(d·log 2 + log A)`: a pointwise real lemma
  (`hull_logLambda_le_half`) and its eventual form under the explicit
  little-o hypothesis `Δ_A = o(lam/log lam)`, `lam = log (2N)`, giving
  `∃ N₀, ∀ N ≥ N₀, (★) ≤ log (N/2)`.  The `Δ_A ≤ Δ + log 3` algebra with
  `X_t = (3g₀+1)·D₀·4^t` is proved as `deltaA_le_delta_add_log_three`.
* **G1a** (`§G1a psiAt identification`): the convolution-Fourier
  identification discharging Sub574's `hrep`: for `p : ↥X → ℝ` on a finset
  `X ⊆ H` (`H` finite) and its extension-by-zero `extProb p : H → ℝ`,
  `fourierCoeff (psiAt p ·) γ = psiCoeff (extProb p) (energy X p) γ`
  **exactly** (no conversion factor; the normalizations of FiniteFourier,
  Sub572 and Sub574 align — see the file notes), hence the Fourier
  inversion expansion `hrep`.
* **G1b** (`§G1b arc boxes and 3/8 assembly`): the complex-arc chord bound
  `‖e^{2πir} − e^{2πis}‖ ≤ 2π|r−s|`, concrete `L`-arc boxes over `Λ₀`
  (`arcBoxQ`, indexed by `↥Λ₀ → Fin L`), the base-phase bound
  `δ₀ = 2π/L` for points in one box, the arithmetic `L ≥ 16π·D·|Λ₀| ⇒
  (|Λ₀|·δ₀)·D ≤ 1/8`, a box-local (pairwise) form of the `3/8` assembly,
  the Sub573-shaped `hoscerr` with `err = 3/8`, and a capstone deriving
  `5·|F₀|/16 ≤ capacityW (F_t)` from the Stage-1/Stage-2 interfaces
  (`hcover`, `hrec`, `hloss`) with `hoscerr` now proved.

Paper sources: `track4-lowD-close/LOWD-CLOSE.md` §§5.2–5.4 (transfer
`ℤ → Z_M`, `M > R₀ + 2R_t`; `(★)`; `(H_hull)`), `phase4-fourier/FOURIER.md`
§§1, 4 (branches, tail/main split), `round6-retention2/FORMALIZE-STAGE2.md`
§5 (the `hrep`/`hbase` hypotheses discharged here).
-/

namespace Erdos787Analytic.RetentionStage3

open Finset
open Erdos787Analytic.W1Formalize
open Erdos787Analytic.W2W3Formalize
open Erdos787Analytic.RetentionFormalize
open Erdos787Analytic.RetentionStage2

/-! ## G3 — transfer `ℤ → ZMod M` -/

section Transfer

/-- **Cast injectivity on an interval of length `< M`.**  If
`hi - lo < M` then `x ↦ (x : ZMod M)` is injective on `Set.Icc lo hi`:
equality of casts gives `(M : ℤ) ∣ b - a`, and `|b - a| ≤ hi - lo < M`
forces `b - a = 0`. -/
theorem intCast_injOn_Icc {M : ℕ} {lo hi : ℤ} (hlen : hi - lo < (M : ℤ)) :
    Set.InjOn (fun x : ℤ => (x : ZMod M)) (Set.Icc lo hi) := by
  intro a ha b hb hab
  rw [Set.mem_Icc] at ha hb
  have hdvd : (M : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b M).mp hab
  have hlt : (b - a).natAbs < M := by
    have habsint : ((b - a).natAbs : ℤ) ≤ hi - lo := by
      rw [Int.natCast_natAbs, abs_le]
      constructor <;> linarith
    have hltint : ((b - a).natAbs : ℤ) < (M : ℤ) := lt_of_le_of_lt habsint hlen
    exact_mod_cast hltint
  by_contra hne
  have hpos : 0 < (b - a).natAbs :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (fun h => hne h.symm))
  have hdvdN : M ∣ (b - a).natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using h
  have hle := Nat.le_of_dvd hpos hdvdN
  omega

/-- Cast injectivity on **sums** of interval elements: if the sum-range
`[2·lo, 2·hi]` has length `< M` (i.e. `2·(hi - lo) < M`), then equality of
the casts of two sums implies equality in `ℤ`.  This is the form needed
for the convolution conditions `a + b = c + d` and the midpoint
conditions `a + b = 2y`. -/
theorem intCast_add_eq_add_of_mem_Icc {M : ℕ} {lo hi : ℤ}
    (hlen : 2 * (hi - lo) < (M : ℤ)) {a b c d : ℤ}
    (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi)
    (hc : c ∈ Set.Icc lo hi) (hd : d ∈ Set.Icc lo hi)
    (h : ((a + b : ℤ) : ZMod M) = ((c + d : ℤ) : ZMod M)) :
    a + b = c + d := by
  rw [Set.mem_Icc] at ha hb hc hd
  exact intCast_injOn_Icc (lo := 2 * lo) (hi := 2 * hi) (by linarith)
    (by rw [Set.mem_Icc]; constructor <;> linarith)
    (by rw [Set.mem_Icc]; constructor <;> linarith) h

/-- **Midpoint preservation, forward**: `x + y = 2z` in `ℤ` implies the
cast identity `(x : ZMod M) + (y : ZMod M) = 2·(z : ZMod M)`, for every
`M` (no oddness needed). -/
theorem cast_add_eq_two_mul_cast {M : ℕ} {x y z : ℤ} (h : x + y = 2 * z) :
    (x : ZMod M) + (y : ZMod M) = 2 * (z : ZMod M) := by
  have h2 := congrArg (fun w : ℤ => (w : ZMod M)) h
  push_cast at h2
  simpa using h2

/-- **Midpoint preservation, reverse**: the cast identity
`(x : ZMod M) + (y : ZMod M) = 2·(z : ZMod M)` with `x, y, z` in an
interval whose sum-range has length `< M` implies `x + y = 2z` in `ℤ`. -/
theorem add_eq_two_mul_of_cast_add_eq {M : ℕ} {lo hi : ℤ}
    (hlen : 2 * (hi - lo) < (M : ℤ)) {x y z : ℤ}
    (hx : x ∈ Set.Icc lo hi) (hy : y ∈ Set.Icc lo hi) (hz : z ∈ Set.Icc lo hi)
    (h : (x : ZMod M) + (y : ZMod M) = 2 * (z : ZMod M)) :
    x + y = 2 * z := by
  have hcast : ((x + y : ℤ) : ZMod M) = ((z + z : ℤ) : ZMod M) := by
    push_cast
    rw [h]; ring
  have := intCast_add_eq_add_of_mem_Icc hlen hx hy hz hz hcast
  linarith [this]

/-- Uniqueness of halves from a chosen inverse of two: `2a = 2b` implies
`a = b` in `ZMod M` given `2·c = 1`. -/
theorem eq_of_two_mul_eq_of_two_mul_eq_one {M : ℕ} {c : ZMod M}
    (hc : (2 : ZMod M) * c = 1) {a b : ZMod M} (h : 2 * a = 2 * b) : a = b := by
  have hc2 : c * 2 = 1 := by rw [mul_comm]; exact hc
  calc a = (c * 2) * a := by rw [hc2, one_mul]
    _ = c * (2 * a) := by ring
    _ = c * (2 * b) := by rw [h]
    _ = (c * 2) * b := by ring
    _ = b := by rw [hc2, one_mul]

/-- **Midpoint preservation, odd-`M` form**: if `2·c = 1` in `ZMod M`
(such a `c` exists for odd `M`, Sub573
`exists_two_mul_eq_one_zmod_of_odd`) and `x + y = 2z` in `ℤ`, then
`zmodMid c (x cast) (y cast) = (z cast)`. -/
theorem zmodMid_cast_of_add_eq {M : ℕ} {c : ZMod M} (hc : (2 : ZMod M) * c = 1)
    {x y z : ℤ} (h : x + y = 2 * z) :
    zmodMid c (x : ZMod M) (y : ZMod M) = (z : ZMod M) := by
  apply eq_of_two_mul_eq_of_two_mul_eq_one hc
  rw [two_mul_zmodMid hc]
  exact cast_add_eq_two_mul_cast h

/-- Existence form for odd `M`: some inverse-of-two coefficient sends the
cast midpoint to the cast of the integer midpoint, whenever the integer
midpoint exists (`x + y = 2z`). -/
theorem exists_zmodMid_cast_eq {M : ℕ} (hM : Odd M) {x y z : ℤ}
    (h : x + y = 2 * z) :
    ∃ c : ZMod M, (2 : ZMod M) * c = 1 ∧
      zmodMid c (x : ZMod M) (y : ZMod M) = (z : ZMod M) := by
  obtain ⟨c, hc⟩ := exists_two_mul_eq_one_zmod_of_odd hM
  exact ⟨c, hc, zmodMid_cast_of_add_eq hc h⟩

/-- The subtype equivalence induced by a map injective on a finset:
`↥F ≃ ↥(F.image f)`. -/
noncomputable def subtypeImageEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset α} {f : α → β}
    (hinj : ∀ a ∈ F, ∀ b ∈ F, f a = f b → a = b) :
    ↥F ≃ ↥(F.image f) where
  toFun x := ⟨f x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨Classical.choose (Finset.mem_image.mp y.2),
    (Classical.choose_spec (Finset.mem_image.mp y.2)).1⟩
  left_inv x := by
    apply Subtype.ext
    exact hinj _ (Classical.choose_spec
      (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩))).1 _ x.2
      (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩))).2
  right_inv y := by
    apply Subtype.ext
    exact (Classical.choose_spec (Finset.mem_image.mp y.2)).2

theorem coe_subtypeImageEquiv_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset α} {f : α → β}
    (hinj : ∀ a ∈ F, ∀ b ∈ F, f a = f b → a = b) (x : ↥F) :
    ((subtypeImageEquiv hinj x : ↥(F.image f)) : β) = f x.1 := rfl

/-- Pushforward of a subtype probability along an injective map. -/
noncomputable def pushProb {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset α} {f : α → β}
    (hinj : ∀ a ∈ F, ∀ b ∈ F, f a = f b → a = b) (p : ↥F → ℝ) :
    ↥(F.image f) → ℝ :=
  fun y => p ((subtypeImageEquiv hinj).symm y)

theorem pushProb_equiv_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset α} {f : α → β}
    (hinj : ∀ a ∈ F, ∀ b ∈ F, f a = f b → a = b) (p : ↥F → ℝ) (x : ↥F) :
    pushProb hinj p (subtypeImageEquiv hinj x) = p x := by
  simp [pushProb]

theorem sum_pushProb {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset α} {f : α → β}
    (hinj : ∀ a ∈ F, ∀ b ∈ F, f a = f b → a = b) (p : ↥F → ℝ) :
    (∑ y, pushProb hinj p y) = ∑ x, p x := by
  rw [← Equiv.sum_comp (subtypeImageEquiv hinj) (pushProb hinj p)]
  exact Finset.sum_congr rfl fun x _ => pushProb_equiv_apply hinj p x

/-- **Energy preservation under an injective cast with injective cast on
sums.**  For `F : Finset ℤ`, `p : ↥F → ℝ`, `f = Int.cast` into `ZMod M`:
if the cast is injective on `F` (`hinj`) and
`cast a + cast b = cast c + cast d → a + b = c + d` on `F` (`hsum`,
which follows from `intCast_add_eq_add_of_mem_Icc` when
`2·(hi - lo) < M`), then `energy (F.image cast) (pushProb hinj p) =
energy F p`.  Proof by the quadruple expansion (`energy_eq_quad_sum`)
and reindexing along `subtypeImageEquiv`; no division by `M` or other
normalization enters because Sub572's `energy` is the unnormalized sum
over the sumset. -/
theorem energy_pushProb_cast {M : ℕ} {F : Finset ℤ} {p : ↥F → ℝ}
    (hinj : ∀ a ∈ F, ∀ b ∈ F, ((a : ZMod M)) = ((b : ZMod M)) → a = b)
    (hsum : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F,
      ((a : ZMod M)) + ((b : ZMod M)) = ((c : ZMod M)) + ((d : ZMod M)) →
        a + b = c + d) :
    energy (F.image fun a : ℤ => ((a : ZMod M))) (pushProb hinj p) = energy F p := by
  classical
  set e : ↥F ≃ ↥(F.image fun a : ℤ => ((a : ZMod M))) := subtypeImageEquiv hinj with he
  have hterm : ∀ a b c d : ↥F,
      (if ((a : ℤ) + (b : ℤ) = (c : ℤ) + (d : ℤ)) then p a * p b * p c * p d else 0) =
        (if (((e a : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
              (((e b : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) =
            (((e c : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
              (((e d : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M)
          then pushProb hinj p (e a) * pushProb hinj p (e b) *
            pushProb hinj p (e c) * pushProb hinj p (e d) else 0) := by
    intro a b c d
    have hcoe : ∀ u : ↥F,
        (((e u : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) =
          ((u.1 : ℤ) : ZMod M) :=
      fun u => coe_subtypeImageEquiv_apply hinj u
    have hiff : (((a : ℤ) : ZMod M)) + (((b : ℤ) : ZMod M)) =
          (((c : ℤ) : ZMod M)) + (((d : ℤ) : ZMod M)) ↔
        (a : ℤ) + (b : ℤ) = (c : ℤ) + (d : ℤ) := by
      constructor
      · intro h; exact hsum a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 h
      · intro h
        have h2 := congrArg (fun w : ℤ => (w : ZMod M)) h
        push_cast at h2
        exact h2
    have hiff' : ((((e a : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
          (((e b : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) =
        (((e c : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
          (((e d : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M)) ↔
        (a : ℤ) + (b : ℤ) = (c : ℤ) + (d : ℤ) := by
      rw [hcoe a, hcoe b, hcoe c, hcoe d]; exact hiff
    have hpa : pushProb hinj p (e a) = p a := pushProb_equiv_apply hinj p a
    have hpb : pushProb hinj p (e b) = p b := pushProb_equiv_apply hinj p b
    have hpc : pushProb hinj p (e c) = p c := pushProb_equiv_apply hinj p c
    have hpd : pushProb hinj p (e d) = p d := pushProb_equiv_apply hinj p d
    by_cases hc : (a : ℤ) + (b : ℤ) = (c : ℤ) + (d : ℤ)
    · rw [ite_eq_left hc, ite_eq_left (hiff'.mpr hc), hpa, hpb, hpc, hpd]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff'.mp h))]
  calc energy (F.image fun a : ℤ => ((a : ZMod M))) (pushProb hinj p)
      = ∑ a' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
          ∑ b' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
          ∑ c' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
          ∑ d' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
            if ((a' : ZMod M) + (b' : ZMod M) = (c' : ZMod M) + (d' : ZMod M))
              then pushProb hinj p a' * pushProb hinj p b' *
                pushProb hinj p c' * pushProb hinj p d' else 0 :=
        energy_eq_quad_sum
    _ = ∑ a : ↥F, ∑ b' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
          ∑ c' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
          ∑ d' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
            if (((e a : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) + (b' : ZMod M) =
                (c' : ZMod M) + (d' : ZMod M)
              then pushProb hinj p (e a) * pushProb hinj p b' *
                pushProb hinj p c' * pushProb hinj p d' else 0 :=
        (Equiv.sum_comp e _).symm
    _ = ∑ a : ↥F, ∑ b : ↥F,
          ∑ c' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
          ∑ d' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
            if (((e a : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
                (((e b : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) =
              (c' : ZMod M) + (d' : ZMod M)
              then pushProb hinj p (e a) * pushProb hinj p (e b) *
                pushProb hinj p c' * pushProb hinj p d' else 0 :=
        Finset.sum_congr rfl fun a _ => (Equiv.sum_comp e _).symm
    _ = ∑ a : ↥F, ∑ b : ↥F, ∑ c : ↥F,
          ∑ d' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
            if (((e a : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
                (((e b : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) =
              (((e c : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) + (d' : ZMod M)
              then pushProb hinj p (e a) * pushProb hinj p (e b) *
                pushProb hinj p (e c) * pushProb hinj p d' else 0 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          (Equiv.sum_comp e _).symm
    _ = ∑ a : ↥F, ∑ b : ↥F, ∑ c : ↥F, ∑ d : ↥F,
          if (((e a : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
              (((e b : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) =
            (((e c : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
              (((e d : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M)
            then pushProb hinj p (e a) * pushProb hinj p (e b) *
              pushProb hinj p (e c) * pushProb hinj p (e d) else 0 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => (Equiv.sum_comp e _).symm
    _ = ∑ a : ↥F, ∑ b : ↥F, ∑ c : ↥F, ∑ d : ↥F,
          if (a : ℤ) + (b : ℤ) = (c : ℤ) + (d : ℤ)
            then p a * p b * p c * p d else 0 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
            (hterm a b c d).symm
    _ = energy F p := (energy_eq_quad_sum).symm

/-- **Triple-convolution preservation.**  Under injectivity of the cast
on `F` and the triple condition `cast x + cast y = cast z + cast t →
x + y = z + t` (for the fixed target `t`), `tripleAt` at the cast target
equals the integer `tripleAt`.  The triple condition follows from
sum-range injectivity (both sides lie in the sum-range) when
`2·(hi - lo) < M` and `t` is in the interval. -/
theorem tripleAt_pushProb_cast {M : ℕ} {F : Finset ℤ} {p : ↥F → ℝ} {t : ℤ}
    (hinj : ∀ a ∈ F, ∀ b ∈ F, ((a : ZMod M)) = ((b : ZMod M)) → a = b)
    (htri : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F,
      ((x : ZMod M)) + ((y : ZMod M)) = ((z : ZMod M)) + ((t : ZMod M)) →
        x + y = z + t) :
    tripleAt (pushProb hinj p) ((t : ZMod M)) = tripleAt p t := by
  classical
  set e : ↥F ≃ ↥(F.image fun a : ℤ => ((a : ZMod M))) := subtypeImageEquiv hinj with he
  have hterm : ∀ x y z : ↥F,
      (if (x : ℤ) + (y : ℤ) = (z : ℤ) + t then p x * p y * p z else 0) =
        (if (((e x : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
              (((e y : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) =
            (((e z : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) + ((t : ZMod M))
          then pushProb hinj p (e x) * pushProb hinj p (e y) *
            pushProb hinj p (e z) else 0) := by
    intro x y z
    have hcoe : ∀ u : ↥F,
        (((e u : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) =
          ((u.1 : ℤ) : ZMod M) :=
      fun u => coe_subtypeImageEquiv_apply hinj u
    have hiff : (((x : ℤ) : ZMod M)) + (((y : ℤ) : ZMod M)) =
          (((z : ℤ) : ZMod M)) + ((t : ZMod M)) ↔
        (x : ℤ) + (y : ℤ) = (z : ℤ) + t := by
      constructor
      · intro h; exact htri x.1 x.2 y.1 y.2 z.1 z.2 h
      · intro h
        have h2 := congrArg (fun w : ℤ => (w : ZMod M)) h
        push_cast at h2
        exact h2
    have hiff' : ((((e x : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
          (((e y : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) =
        (((e z : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
          ((t : ZMod M))) ↔
        (x : ℤ) + (y : ℤ) = (z : ℤ) + t := by
      rw [hcoe x, hcoe y, hcoe z]; exact hiff
    have hpx : pushProb hinj p (e x) = p x := pushProb_equiv_apply hinj p x
    have hpy : pushProb hinj p (e y) = p y := pushProb_equiv_apply hinj p y
    have hpz : pushProb hinj p (e z) = p z := pushProb_equiv_apply hinj p z
    by_cases hc : (x : ℤ) + (y : ℤ) = (z : ℤ) + t
    · rw [ite_eq_left hc, ite_eq_left (hiff'.mpr hc), hpx, hpy, hpz]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff'.mp h))]
  unfold tripleAt
  calc (∑ a' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
        ∑ b' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
        ∑ c' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
          if ((a' : ZMod M) + (b' : ZMod M) = (c' : ZMod M) + ((t : ZMod M)))
            then pushProb hinj p a' * pushProb hinj p b' * pushProb hinj p c'
            else 0)
      = ∑ x : ↥F, ∑ b' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
          ∑ c' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
            if (((e x : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) + (b' : ZMod M) =
                (c' : ZMod M) + ((t : ZMod M))
              then pushProb hinj p (e x) * pushProb hinj p b' * pushProb hinj p c'
              else 0 :=
        (Equiv.sum_comp e _).symm
    _ = ∑ x : ↥F, ∑ y : ↥F,
          ∑ c' : ↥(F.image fun a : ℤ => ((a : ZMod M))),
            if (((e x : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
                (((e y : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) =
              (c' : ZMod M) + ((t : ZMod M))
              then pushProb hinj p (e x) * pushProb hinj p (e y) * pushProb hinj p c'
              else 0 :=
        Finset.sum_congr rfl fun x _ => (Equiv.sum_comp e _).symm
    _ = ∑ x : ↥F, ∑ y : ↥F, ∑ z : ↥F,
          if (((e x : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) +
              (((e y : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) =
            (((e z : ↥(F.image fun a : ℤ => ((a : ZMod M))))) : ZMod M) + ((t : ZMod M))
            then pushProb hinj p (e x) * pushProb hinj p (e y) * pushProb hinj p (e z)
            else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          (Equiv.sum_comp e _).symm
    _ = ∑ x : ↥F, ∑ y : ↥F, ∑ z : ↥F,
          if (x : ℤ) + (y : ℤ) = (z : ℤ) + t then p x * p y * p z else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => (hterm x y z).symm

/-- **`psiAt` preservation**: the certificate at a cast point equals the
integer certificate, under the hypotheses of `energy_pushProb_cast` and
`tripleAt_pushProb_cast`. -/
theorem psiAt_pushProb_cast {M : ℕ} {F : Finset ℤ} {p : ↥F → ℝ} {t : ℤ}
    (hinj : ∀ a ∈ F, ∀ b ∈ F, ((a : ZMod M)) = ((b : ZMod M)) → a = b)
    (hsum : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F,
      ((a : ZMod M)) + ((b : ZMod M)) = ((c : ZMod M)) + ((d : ZMod M)) →
        a + b = c + d)
    (htri : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F,
      ((x : ZMod M)) + ((y : ZMod M)) = ((z : ZMod M)) + ((t : ZMod M)) →
        x + y = z + t) :
    psiAt (pushProb hinj p) ((t : ZMod M)) = psiAt p t := by
  unfold psiAt
  rw [tripleAt_pushProb_cast hinj htri, energy_pushProb_cast hinj hsum]

/-- `alphaTarget` is `≤ a` iff every independent set has card `≤ a`
(sufficient direction, the one used for transfer). -/
theorem alphaTarget_le_of_forall {G : Type*} [AddCommGroup G] [DecidableEq G]
    {X T : Finset G} {a : ℕ}
    (h : ∀ S ∈ targetIndepFamily X T, S.card ≤ a) :
    alphaTarget X T ≤ a := by
  unfold alphaTarget
  apply Finset.max'_le
  intro y hy
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hy
  exact h S hS

/-- **Independent sets correspond under cast, and `alphaMid` is
preserved.**  If `X, Y ⊆ Set.Icc lo hi` in `ℤ` and `2·(hi - lo) < M`,
then `alphaMid (X.image cast) (Y.image cast) = alphaMid X Y` in
`ZMod M`.  The adjacency equivalence used is
`a + b = y + y ↔ cast a + cast b = cast y + cast y` for `a, b ∈ X`,
`y ∈ Y` (forward by the cast homomorphism, backward by sum-range
injectivity); independent sets are pulled back along
`S ↦ X.filter (cast · ∈ S)`, which preserves cardinality by injectivity
on `X`. -/
theorem alphaMid_cast_eq {M : ℕ} {lo hi : ℤ} (hlen2 : 2 * (hi - lo) < (M : ℤ))
    {X Y : Finset ℤ}
    (hX : ∀ a ∈ X, a ∈ Set.Icc lo hi) (hY : ∀ a ∈ Y, a ∈ Set.Icc lo hi) :
    alphaMid (X.image fun a : ℤ => ((a : ZMod M))) (Y.image fun a : ℤ => ((a : ZMod M)))
      = alphaMid X Y := by
  classical
  have hlen : hi - lo < (M : ℤ) := by
    have hM0 : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg M
    by_cases h : 0 ≤ hi - lo <;> linarith
  have hinjX : ∀ a ∈ X, ∀ b ∈ X, ((a : ZMod M)) = ((b : ZMod M)) → a = b :=
    fun a ha b hb h => intCast_injOn_Icc hlen (hX a ha) (hX b hb) h
  have hadj : ∀ a ∈ X, ∀ b ∈ X, ∀ y ∈ Y,
      (a + b = y + y ↔ ((a : ZMod M)) + ((b : ZMod M)) =
        ((y : ZMod M)) + ((y : ZMod M))) := by
    intro a ha b hb y hy
    constructor
    · intro h
      have h2 := congrArg (fun w : ℤ => (w : ZMod M)) h
      push_cast at h2
      exact h2
    · intro h
      have hcast : ((a + b : ℤ) : ZMod M) = ((y + y : ℤ) : ZMod M) := by
        push_cast
        exact h
      exact intCast_add_eq_add_of_mem_Icc hlen2 (hX a ha) (hX b hb) (hY y hy)
        (hY y hy) hcast
  have hmem_iff : ∀ a ∈ X, ∀ b ∈ X,
      (a + b ∈ doubleFinset Y ↔
        ((a : ZMod M)) + ((b : ZMod M)) ∈
          doubleFinset (Y.image fun a : ℤ => ((a : ZMod M)))) := by
    intro a ha b hb
    rw [mem_doubleFinset, mem_doubleFinset]
    constructor
    · rintro ⟨y, hy, hyy⟩
      exact ⟨((y : ZMod M)), Finset.mem_image.mpr ⟨y, hy, rfl⟩,
        ((hadj a ha b hb y hy).mp hyy.symm).symm⟩
    · rintro ⟨y', hy', hyy⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      refine ⟨y, hy, ?_⟩
      exact ((hadj a ha b hb y hy).mpr hyy.symm).symm
  apply le_antisymm
  · -- image side ≤ integer side: pull back independent sets
    unfold alphaMid
    apply alphaTarget_le_of_forall
    intro S' hS'
    rw [mem_targetIndepFamily] at hS'
    obtain ⟨hS'sub, hS'indep⟩ := hS'
    set S : Finset ℤ := X.filter (fun a : ℤ => ((a : ZMod M)) ∈ S') with hSdef
    have hScard : S.card = S'.card := by
      have himage : S.image (fun a : ℤ => ((a : ZMod M))) = S' := by
        ext y
        simp only [hSdef, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨a, ⟨haX, haS⟩, rfl⟩; exact haS
        · intro hy
          obtain ⟨a, haX, rfl⟩ := Finset.mem_image.mp (hS'sub hy)
          exact ⟨a, ⟨haX, hy⟩, rfl⟩
      rw [← himage, Finset.card_image_of_injOn]
      intro a ha b hb hab
      simp only [hSdef, Finset.mem_coe, Finset.mem_filter] at ha hb
      exact hinjX a ha.1 b hb.1 hab
    rw [← hScard]
    apply card_le_alphaMid (Finset.filter_subset _ X)
    intro a ha b hb hab hmem
    simp only [Finset.mem_filter] at ha hb
    have hcastmem : ((a : ZMod M)) + ((b : ZMod M)) ∈
        doubleFinset (Y.image fun a : ℤ => ((a : ZMod M))) :=
      (hmem_iff a ha.1 b hb.1).mp hmem
    have hne : ((a : ZMod M)) ≠ ((b : ZMod M)) :=
      fun h => hab (hinjX a ha.1 b hb.1 h)
    exact hS'indep _ ha.2 _ hb.2 hne hcastmem
  · -- integer side ≤ image side: push forward independent sets
    unfold alphaMid
    apply alphaTarget_le_of_forall
    intro S hS
    rw [mem_targetIndepFamily] at hS
    obtain ⟨hSsub, hSindep⟩ := hS
    set S' : Finset (ZMod M) := S.image (fun a : ℤ => ((a : ZMod M))) with hS'def
    have hScard : S'.card = S.card := by
      rw [hS'def, Finset.card_image_of_injOn]
      intro a ha b hb hab
      exact hinjX a (hSsub ha) b (hSsub hb) hab
    rw [← hScard]
    have hmem : S' ∈ targetIndepFamily (X.image fun a : ℤ => ((a : ZMod M)))
        (doubleFinset (Y.image fun a : ℤ => ((a : ZMod M)))) := by
      rw [mem_targetIndepFamily]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [hS'def, Finset.mem_image] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        exact Finset.mem_image.mpr ⟨a, hSsub ha, rfl⟩
      · intro a' ha b' hb' hne hmem
        rw [hS'def, Finset.mem_image] at ha hb'
        obtain ⟨a, haS, rfl⟩ := ha
        obtain ⟨b, hbS, rfl⟩ := hb'
        have hab : a ≠ b := fun h => hne (by rw [h])
        have := hSindep a haS b hbS hab
        exact this ((hmem_iff a (hSsub haS) b (hSsub hbS)).mpr hmem)
    calc S'.card ≤ alphaTarget (X.image fun a : ℤ => ((a : ZMod M)))
          (doubleFinset (Y.image fun a : ℤ => ((a : ZMod M)))) :=
        card_le_alphaTarget (mem_targetIndepFamily.mp hmem).1
          (mem_targetIndepFamily.mp hmem).2
      _ = alphaMid (X.image fun a : ℤ => ((a : ZMod M)))
          (Y.image fun a : ℤ => ((a : ZMod M))) := rfl

end Transfer

/-! ## G5 — hull `(★)` from `Δ = o(lam / log lam)` -/

section Hull

/-- `log 2 ≤ 1`. -/
theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- The `Δ_A ≤ Δ + log 3` algebra of LOWD-CLOSE §5.3, with
`X_t = (3g₀ + 1)·D₀·4^t`, `Δ = log X_t`, `Δ_A = log (2 + X_t)`
(using `X_t ≥ 1`, so `2 + X_t ≤ 3·X_t`). -/
theorem deltaA_le_delta_add_log_three {g0 D0 : ℝ} {t : ℕ}
    (hg0 : 0 ≤ g0) (hD0 : 1 ≤ D0) :
    Real.log (2 + (3 * g0 + 1) * D0 * (4 : ℝ) ^ t) ≤
      Real.log ((3 * g0 + 1) * D0 * (4 : ℝ) ^ t) + Real.log 3 := by
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  have hXt : (1 : ℝ) ≤ (3 * g0 + 1) * D0 * (4 : ℝ) ^ t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD0) (sub_nonneg.mpr h4),
      mul_nonneg hg0 (sub_nonneg.mpr hD0), mul_nonneg hg0 (sub_nonneg.mpr h4)]
  have hpos : (0 : ℝ) < (3 * g0 + 1) * D0 * (4 : ℝ) ^ t := by positivity
  calc Real.log (2 + (3 * g0 + 1) * D0 * (4 : ℝ) ^ t)
      ≤ Real.log (3 * ((3 * g0 + 1) * D0 * (4 : ℝ) ^ t)) :=
        Real.log_le_log (by linarith) (by linarith)
    _ = Real.log ((3 * g0 + 1) * D0 * (4 : ℝ) ^ t) + Real.log 3 := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hpos)]; ring

/-- Monotonicity step: `MP2 ≤ X_t` implies `log (2 + MP2) ≤ log (2 + X_t)`. -/
theorem log_two_add_le_of_le {MP2 Xt : ℝ} (hMP2 : 0 ≤ MP2) (h : MP2 ≤ Xt) :
    Real.log (2 + MP2) ≤ Real.log (2 + Xt) :=
  Real.log_le_log (by linarith) (by linarith)

/-- **Pointwise `(★)` bound (LOWD-CLOSE §5.3–5.4, explicit constants).**
Fixed `D0, K ≥ 1`, large parameter `lam ≥ (128K² + 32)²`, and reals
`Δ_A, d, L, t, aℓ` satisfying
`Δ_A ≤ (16384·D0³·(K+1))⁻¹·(lam/log lam)` (the `ε`-smallness that the
little-o hypothesis `Δ_A = o(lam/log lam)` supplies eventually),
`d ≤ 128·D₀²·Δ_A`, `L ≤ 2048π·D₀³·Δ_A + 2`, `t ≤ K·log lam`,
`aℓ ≤ K·log lam` (with `aℓ = log A`).  Then
`d·log L + log t + t·(d·log 2 + aℓ) ≤ lam/2`. -/
theorem hull_logLambda_le_half {D0 K lam ΔA d L t aℓ : ℝ}
    (hD0 : 1 ≤ D0) (hK : 1 ≤ K)
    (hlam : (128 * K ^ 2 + 32) ^ 2 ≤ lam)
    (hΔ0 : 0 ≤ ΔA)
    (hΔle : ΔA ≤ (1 / (16384 * D0 ^ 3 * (K + 1))) * (lam / Real.log lam))
    (hd0 : 0 ≤ d) (hdle : d ≤ 128 * D0 ^ 2 * ΔA)
    (hL1 : 1 ≤ L) (hLle : L ≤ 2048 * Real.pi * D0 ^ 3 * ΔA + 2)
    (ht1 : 1 ≤ t) (htle : t ≤ K * Real.log lam)
    (ha0 : 0 ≤ aℓ) (hale : aℓ ≤ K * Real.log lam) :
    d * Real.log L + Real.log t + t * (d * Real.log 2 + aℓ) ≤ lam / 2 := by
  set ℓ : ℝ := Real.log lam with hℓdef
  set s : ℝ := Real.sqrt lam with hsdef
  set q : ℝ := Real.sqrt s with hqdef
  have hD0nn : (0 : ℝ) ≤ D0 := by linarith
  have hbase : 32 ≤ 128 * K ^ 2 + 32 := by
    have := sq_nonneg K; linarith
  have hlamnn : 0 ≤ lam := le_trans (sq_nonneg _) hlam
  have hlampos : 0 < lam :=
    lt_of_lt_of_le (pow_pos (by positivity : (0 : ℝ) < 128 * K ^ 2 + 32) 2) hlam
  have hs128 : 128 * K ^ 2 + 32 ≤ s := by
    have h1 : (128 * K ^ 2 + 32) ^ 2 ≤ s ^ 2 := by
      rw [hsdef, Real.sq_sqrt hlamnn]; exact hlam
    have h2 : |(128 * K ^ 2 + 32 : ℝ)| ≤ |s| := sq_le_sq.mp h1
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg lam)] at h2
    exact h2
  have hs2 : s ^ 2 = lam := by
    rw [hsdef]; exact Real.sq_sqrt hlamnn
  have hsnn : 0 ≤ s := Real.sqrt_nonneg lam
  have h1024 : (1024 : ℝ) ≤ lam := by
    have h1 : (1024 : ℝ) ≤ (128 * K ^ 2 + 32) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hbase)
        (show (0 : ℝ) ≤ 128 * K ^ 2 + 32 + 32 by positivity)]
    linarith
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef, Real.le_log_iff_exp_le hlampos]
    exact le_trans (by linarith [Real.exp_one_lt_d9]) h1024
  have hℓpos : 0 < ℓ := by linarith
  have hℓs : ℓ ≤ 2 * s := by
    have h1 : Real.log lam = 2 * Real.log s := by
      rw [hsdef, Real.log_sqrt hlamnn]; ring
    have h2 := Real.log_le_sub_one_of_pos (show 0 < s by
      rw [hsdef]; exact Real.sqrt_pos.mpr hlampos)
    rw [hℓdef, h1]; linarith
  have hℓq : ℓ ≤ 4 * q := by
    have h1 : Real.log s = 2 * Real.log q := by
      rw [hqdef, Real.log_sqrt hsnn]; ring
    have h2 : Real.log lam = 2 * Real.log s := by
      rw [hsdef, Real.log_sqrt hlamnn]; ring
    have h3 := Real.log_le_sub_one_of_pos (show 0 < q by
      rw [hqdef, hsdef]; exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlampos))
    rw [hℓdef, h2, h1]; linarith
  have hq2 : q ^ 2 = s := by rw [hqdef]; exact Real.sq_sqrt hsnn
  have hℓsq : ℓ ^ 2 ≤ 16 * s := by
    have h1 : ℓ ^ 2 ≤ (4 * q) ^ 2 :=
      pow_le_pow_left₀ hℓpos.le hℓq 2
    nlinarith [h1, hq2]
  -- consequences of `s ≥ 128K² + 32`
  have hs32 : 32 ≤ s := by linarith [hs128, sq_nonneg K]
  have h128K : 128 * K ^ 2 ≤ s := by linarith [hs128]
  have hKℓ : K * ℓ ≤ lam := by
    calc K * ℓ ≤ K * (2 * s) :=
          mul_le_mul_of_nonneg_left hℓs (by linarith)
      _ = (2 * K) * s := by ring
      _ ≤ s * s := by
          apply mul_le_mul_of_nonneg_right _ hsnn
          nlinarith [hs128, sq_nonneg K, mul_nonneg (by linarith : (0 : ℝ) ≤ K - 1)
            (by linarith : (0 : ℝ) ≤ K)]
      _ = lam := by rw [← hs2]; ring
  have hℓlam16 : ℓ ≤ lam / 16 := by
    have h1 : (32 : ℝ) * s ≤ s * s :=
      mul_le_mul_of_nonneg_right hs32 hsnn
    nlinarith [hℓs, hs2, h1]
  have hKℓsq : K ^ 2 * ℓ ^ 2 ≤ lam / 8 := by
    calc K ^ 2 * ℓ ^ 2 ≤ K ^ 2 * (16 * s) :=
          mul_le_mul_of_nonneg_left hℓsq (sq_nonneg K)
      _ = (16 * K ^ 2) * s := by ring
      _ ≤ (s / 8) * s := by
          apply mul_le_mul_of_nonneg_right _ hsnn
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K - 1)
            (by linarith : (0 : ℝ) ≤ K)]
      _ = lam / 8 := by rw [← hs2]; ring
  -- the `Δ_A·ℓ` bound and the two `d`-terms
  have hCpos : (0 : ℝ) < 16384 * D0 ^ 3 * (K + 1) := by positivity
  have hΔℓ : ΔA * ℓ ≤ lam / (16384 * D0 ^ 3 * (K + 1)) := by
    have h1 : ΔA * ℓ ≤ ((1 / (16384 * D0 ^ 3 * (K + 1))) * (lam / ℓ)) * ℓ :=
      mul_le_mul_of_nonneg_right hΔle hℓpos.le
    have h2 : ((1 / (16384 * D0 ^ 3 * (K + 1))) * (lam / ℓ)) * ℓ
        = lam / (16384 * D0 ^ 3 * (K + 1)) := by
      field_simp
    linarith only [h1, h2.le]
  have hdℓ : d * ℓ ≤ lam / 128 := by
    have h1 : d * ℓ ≤ (128 * D0 ^ 2) * (ΔA * ℓ) := by
      have := mul_le_mul_of_nonneg_right hdle hℓpos.le
      linarith only [this]
    have h2 : (128 * D0 ^ 2) * (lam / (16384 * D0 ^ 3 * (K + 1)))
        = lam / (128 * D0 * (K + 1)) := by
      field_simp
      ring
    have h3 : lam / (128 * D0 * (K + 1)) ≤ lam / 128 := by
      apply div_le_div_of_nonneg_left hlamnn (by norm_num) _
      · have hprod : (1 : ℝ) * 1 ≤ D0 * (K + 1) :=
          mul_le_mul hD0 (by linarith) (by norm_num) (by linarith)
        nlinarith only [hprod]
    linarith only [h1, h2.le, h3, mul_le_mul_of_nonneg_left hΔℓ
      (by positivity : (0 : ℝ) ≤ 128 * D0 ^ 2)]
  have hKdℓ : K * (d * ℓ) ≤ lam / 128 := by
    have h1 : K * (d * ℓ) ≤ K * ((128 * D0 ^ 2) * (ΔA * ℓ)) := by
      have h2 : d * ℓ ≤ (128 * D0 ^ 2) * (ΔA * ℓ) := by
        have := mul_le_mul_of_nonneg_right hdle hℓpos.le
        linarith only [this]
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    have h2 : K * ((128 * D0 ^ 2) * (lam / (16384 * D0 ^ 3 * (K + 1))))
        = (K * lam) / (128 * D0 * (K + 1)) := by
      field_simp
      ring
    have h3 : (K * lam) / (128 * D0 * (K + 1)) ≤ lam / 128 := by
      have hDK : K ≤ D0 * (K + 1) := by
        have h1 : (0 : ℝ) ≤ (D0 - 1) * K :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith only [h1, hD0]
      have h2 : lam * K ≤ lam * (D0 * (K + 1)) :=
        mul_le_mul_of_nonneg_left hDK hlamnn
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 128 * D0 * (K + 1))]
      linarith only [h2]
    have h4 : K * ((128 * D0 ^ 2) * (ΔA * ℓ)) ≤
        K * ((128 * D0 ^ 2) * (lam / (16384 * D0 ^ 3 * (K + 1)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hΔℓ (by positivity)) (by linarith)
    linarith only [h1, h2.le, h3, h4]
  -- `L ≤ lam`, hence `log L ≤ ℓ`
  have hLlam : L ≤ lam := by
    have h1 : 2048 * Real.pi * D0 ^ 3 * ΔA ≤ 8192 * D0 ^ 3 * ΔA := by
      have hπ : Real.pi ≤ 4 := Real.pi_le_four
      have hnn : (0 : ℝ) ≤ D0 ^ 3 * ΔA := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hπ hnn]
    have h2 : (8192 * D0 ^ 3) * ΔA ≤ lam / (2 * (K + 1) * ℓ) := by
      have h3 : (8192 * D0 ^ 3) * ΔA ≤
          (8192 * D0 ^ 3) * ((1 / (16384 * D0 ^ 3 * (K + 1))) * (lam / ℓ)) :=
        mul_le_mul_of_nonneg_left hΔle (by positivity)
      have h4 : (8192 * D0 ^ 3) * ((1 / (16384 * D0 ^ 3 * (K + 1))) * (lam / ℓ))
          = lam / (2 * (K + 1) * ℓ) := by
        field_simp
        ring
      linarith only [h3, h4.le]
    have h5 : lam / (2 * (K + 1) * ℓ) ≤ lam / 4 := by
      apply div_le_div_of_nonneg_left hlamnn (by norm_num) _
      have hprod : (2 : ℝ) * 1 ≤ (K + 1) * ℓ :=
        mul_le_mul (by linarith) hℓ1 (by norm_num) (by linarith)
      linarith only [hprod]
    linarith only [hLle, h1, h2, h5, h1024]
  have hlogL : Real.log L ≤ ℓ := by
    rw [hℓdef]
    exact Real.log_le_log (by linarith) hLlam
  have hlogt : Real.log t ≤ ℓ := by
    rw [hℓdef]
    exact Real.log_le_log (by linarith) (le_trans htle hKℓ)
  -- assemble
  have hterm1 : d * Real.log L ≤ lam / 128 :=
    le_trans (mul_le_mul_of_nonneg_left hlogL hd0) hdℓ
  have hterm2 : t * (d * Real.log 2 + aℓ) ≤ K * (d * ℓ) + K ^ 2 * ℓ ^ 2 := by
    have hbr : d * Real.log 2 + aℓ ≤ d + K * ℓ := by
      have h1 : d * Real.log 2 ≤ d * 1 :=
        mul_le_mul_of_nonneg_left log_two_le_one hd0
      linarith [h1, hale]
    have hbrnn : (0 : ℝ) ≤ d + K * ℓ := by positivity
    have hbrnn2 : (0 : ℝ) ≤ d * Real.log 2 + aℓ :=
      add_nonneg (mul_nonneg hd0 (Real.log_nonneg (by norm_num))) ha0
    calc t * (d * Real.log 2 + aℓ) ≤ (K * ℓ) * (d + K * ℓ) :=
          mul_le_mul htle hbr hbrnn2 (mul_nonneg (by linarith) hℓpos.le)
      _ = K * (d * ℓ) + K ^ 2 * ℓ ^ 2 := by ring
  linarith only [hterm1, hlogt, hℓlam16, hterm2, hKdℓ, hKℓsq, hlamnn]

/-- **Eventual `(★)` under `Δ_A = o(lam/log lam)`.**  With `lam(N) = log (2N)`
and functions `ΔA, d, L, t, aℓ` of `N` satisfying the §5.3 bounds and
`t, aℓ = O(log lam)`, the little-o hypothesis (in explicit
`∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, …` form) implies
`∃ N₀, ∀ N ≥ N₀, d·log L + log t + t·(d·log 2 + aℓ) ≤ log (N/2)`,
i.e. condition `(★)` of LOWD-CLOSE §5.4 (consumed by Sub573
`five_mul_card_div_sixteen_le_capacityW_of_log_star`). -/
theorem exists_eventually_hstar {D0 K : ℝ} (hD0 : 1 ≤ D0) (hK : 1 ≤ K)
    {ΔA d L t aℓ : ℕ → ℝ}
    (hΔ0 : ∀ N, 0 ≤ ΔA N)
    (hd0 : ∀ N, 0 ≤ d N) (hdle : ∀ N, d N ≤ 128 * D0 ^ 2 * ΔA N)
    (hL1 : ∀ N, 1 ≤ L N) (hLle : ∀ N, L N ≤ 2048 * Real.pi * D0 ^ 3 * ΔA N + 2)
    (ht1 : ∀ N, 1 ≤ t N)
    (htle : ∀ N, t N ≤ K * Real.log (Real.log (2 * (N : ℝ))))
    (ha0 : ∀ N, 0 ≤ aℓ N)
    (hale : ∀ N, aℓ N ≤ K * Real.log (Real.log (2 * (N : ℝ))))
    (hΔlit : ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N ≥ N0,
      ΔA N ≤ ε * (Real.log (2 * (N : ℝ)) / Real.log (Real.log (2 * (N : ℝ))))) :
    ∃ N0 : ℕ, ∀ N ≥ N0,
      d N * Real.log (L N) + Real.log (t N) +
        t N * (d N * Real.log 2 + aℓ N) ≤ Real.log ((N : ℝ) / 2) := by
  have hD0pos : (0 : ℝ) < D0 := by linarith
  have ε0pos : (0 : ℝ) < 1 / (16384 * D0 ^ 3 * (K + 1)) := by positivity
  obtain ⟨N1, hN1⟩ := hΔlit _ ε0pos
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℕ, ∀ N ≥ N2,
      (128 * K ^ 2 + 32) ^ 2 ≤ Real.log (2 * (N : ℝ)) := by
    refine ⟨Nat.ceil (Real.exp ((128 * K ^ 2 + 32) ^ 2)), fun N hN => ?_⟩
    have hN2 : Real.exp ((128 * K ^ 2 + 32) ^ 2) ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp ((128 * K ^ 2 + 32) ^ 2))
      have hcast : ((Nat.ceil (Real.exp ((128 * K ^ 2 + 32) ^ 2)) : ℕ) : ℝ) ≤
          (N : ℝ) := by exact_mod_cast hN
      linarith
    have h2N : Real.exp ((128 * K ^ 2 + 32) ^ 2) ≤ 2 * (N : ℝ) := by
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    calc (128 * K ^ 2 + 32) ^ 2 = Real.log (Real.exp ((128 * K ^ 2 + 32) ^ 2)) := by
          rw [Real.log_exp]
      _ ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (Real.exp_pos _) h2N
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have hN1' : N ≥ N1 := le_trans (le_max_left _ _) hN
  have hN2' : N ≥ N2 := le_trans (le_max_right _ _) hN
  have hlam := hN2 N hN2'
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h1 : (1024 : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
      have hbase : 32 ≤ 128 * K ^ 2 + 32 := by
        have := sq_nonneg K; linarith
      have hsq : (1024 : ℝ) ≤ (128 * K ^ 2 + 32) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hbase)
          (show (0 : ℝ) ≤ 128 * K ^ 2 + 32 + 32 by positivity)]
      linarith
    by_contra hcon
    push Not at hcon
    have : (N : ℝ) = 0 := by
      have hnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    have hlog0 : Real.log (2 * (N : ℝ)) = 0 := by rw [this]; simp
    rw [hlog0] at h1
    norm_num at h1
  have hpoint := hull_logLambda_le_half (D0 := D0) (K := K)
    (lam := Real.log (2 * (N : ℝ))) (ΔA := ΔA N) (d := d N) (L := L N)
    (t := t N) (aℓ := aℓ N) hD0 hK hlam (hΔ0 N) (hN1 N hN1') (hd0 N) (hdle N)
    (hL1 N) (hLle N) (ht1 N) (htle N) (ha0 N) (hale N)
  have hlogN2 : Real.log ((N : ℝ) / 2) =
      Real.log (2 * (N : ℝ)) - 2 * Real.log 2 := by
    rw [Real.log_div (ne_of_gt hNpos) (by norm_num),
      Real.log_mul (by norm_num) (ne_of_gt hNpos)]
    ring
  have hlam1024 : (1024 : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
    have hbase : 32 ≤ 128 * K ^ 2 + 32 := by
      have := sq_nonneg K; linarith
    have hsq : (1024 : ℝ) ≤ (128 * K ^ 2 + 32) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hbase)
        (show (0 : ℝ) ≤ 128 * K ^ 2 + 32 + 32 by positivity)]
    linarith
  rw [hlogN2]
  nlinarith [hpoint, hlam1024, log_two_le_one]

end Hull

/-! ## G1a — identification of Sub572 `psiAt` with Sub574 `psiCoeff`

Finite group `H`, finset `X ⊆ H`, `p : ↥X → ℝ` (Sub572 convention), and
`extProb p : H → ℝ` its extension by zero (the function to feed into
Sub574's `spectrumCoeff`/`psiCoeff`, which are functions on all of `H`).

Normalization check (the three conventions align **exactly**, no
conversion factor): `FiniteFourier.fourierCoeff f γ = (card H)⁻¹∑_x f x
· conj (γ x)`; Sub574 `spectrumCoeff p γ = fourierCoeff (M • p) γ =
∑_x p x·conj (γ x)` (their `a_γ`), and `psiCoeff p E γ =
‖a_γ‖²·a_γ/((M·E : ℂ))`.  Sub572 `psiAt p t = tripleAt p t / energy X p`
with `tripleAt p t = ∑_{x+y=z+t} p x·p y·p z` (subtype sums).  Summing
`tripleAt` against `conj (γ t)` over `t ∈ H` gives
`(∑_x p x·conj γx)²·(∑_z p z·γz) = a_γ²·conj(a_γ) = ‖a_γ‖²·a_γ`, and the
outer `(card H)⁻¹` of `fourierCoeff` together with the `/E` of `psiAt`
produces exactly `‖a_γ‖²·a_γ/(M·E)`.  Hence Sub574's `hrep` is discharged
in `psiAt_eq_sum_psiCoeff` below, with `E := energy X p` and
`p := extProb p` (note `∑_x (extProb p x)² = ∑_{↥X} p²`, so Sub574's
`D = (∑ p²)/E` is the same number in both conventions). -/

section G1aIdentification

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- Extension by zero of a subtype probability to the whole group. -/
def extProb {X : Finset H} (p : ↥X → ℝ) : H → ℝ :=
  fun x => if h : x ∈ X then p ⟨x, h⟩ else 0

omit [AddCommGroup H] [Fintype H] in
theorem extProb_apply_of_mem {X : Finset H} {p : ↥X → ℝ} {x : H} (hx : x ∈ X) :
    extProb p x = p ⟨x, hx⟩ := dite_eq_left hx

omit [AddCommGroup H] [Fintype H] in
theorem extProb_apply_of_not_mem {X : Finset H} {p : ↥X → ℝ} {x : H}
    (hx : x ∉ X) : extProb p x = 0 := dite_eq_right hx

omit [AddCommGroup H] [Fintype H] in
theorem extProb_nonneg {X : Finset H} {p : ↥X → ℝ} (hp0 : ∀ x, 0 ≤ p x) :
    ∀ x, 0 ≤ extProb p x := by
  intro x
  by_cases hx : x ∈ X
  · rw [extProb_apply_of_mem hx]; exact hp0 _
  · rw [extProb_apply_of_not_mem hx]

omit [AddCommGroup H] in
/-- Subtype sums against `extProb` are sums over the subtype. -/
theorem sum_extProb_mul_complex {X : Finset H} {p : ↥X → ℝ} {f : H → ℂ} :
    (∑ x : H, ((extProb p x : ℝ) : ℂ) * f x) =
      ∑ x : ↥X, ((p x : ℝ) : ℂ) * f x.1 := by
  calc (∑ x : H, ((extProb p x : ℝ) : ℂ) * f x)
      = ∑ x ∈ X, ((extProb p x : ℝ) : ℂ) * f x := by
        symm
        apply Finset.sum_subset (Finset.subset_univ X)
        intro x _ hxnot
        rw [extProb_apply_of_not_mem hxnot]
        simp
    _ = ∑ x : ↥X, ((extProb p x.1 : ℝ) : ℂ) * f x.1 :=
        (Finset.sum_attach X _).symm
    _ = ∑ x : ↥X, ((p x : ℝ) : ℂ) * f x.1 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [extProb_apply_of_mem x.2]

omit [AddCommGroup H] in
theorem sum_extProb_mul {X : Finset H} {p : ↥X → ℝ} {g : H → ℝ} :
    (∑ x : H, extProb p x * g x) = ∑ x : ↥X, p x * g x.1 := by
  calc (∑ x : H, extProb p x * g x)
      = ∑ x ∈ X, extProb p x * g x := by
        symm
        apply Finset.sum_subset (Finset.subset_univ X)
        intro x _ hxnot
        rw [extProb_apply_of_not_mem hxnot, zero_mul]
    _ = ∑ x : ↥X, extProb p x.1 * g x.1 := (Finset.sum_attach X _).symm
    _ = ∑ x : ↥X, p x * g x.1 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [extProb_apply_of_mem x.2]

omit [AddCommGroup H] in
theorem sum_extProb_eq {X : Finset H} {p : ↥X → ℝ} :
    (∑ x : H, extProb p x) = ∑ x : ↥X, p x := by
  have h := sum_extProb_mul (p := p) (g := fun _ => (1 : ℝ))
  simpa using h

omit [AddCommGroup H] in
theorem sum_extProb_sq {X : Finset H} {p : ↥X → ℝ} :
    (∑ x : H, (extProb p x) ^ 2) = ∑ x : ↥X, (p x) ^ 2 := by
  calc (∑ x : H, (extProb p x) ^ 2)
      = ∑ x : H, extProb p x * extProb p x :=
        Finset.sum_congr rfl fun x _ => by rw [pow_two]
    _ = ∑ x : ↥X, p x * extProb p x.1 := sum_extProb_mul
    _ = ∑ x : ↥X, (p x) ^ 2 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [extProb_apply_of_mem x.2, pow_two]

omit [AddCommGroup H] in
theorem sum_sq_extProb_pos {X : Finset H} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    0 < ∑ x : H, (extProb p x) ^ 2 := by
  rw [sum_extProb_sq]
  obtain ⟨u, hu⟩ := exists_ne_zero_of_sum_eq_one hp1
  have h1 : (0 : ℝ) < p u ^ 2 :=
    pow_pos (lt_of_le_of_ne (hp0 u) (Ne.symm hu)) 2
  exact lt_of_lt_of_le h1
    (Finset.single_le_sum (fun x _ => sq_nonneg (p x)) (Finset.mem_univ u))

/-- The spectrum coefficient of the extension, as a subtype sum. -/
theorem spectrumCoeff_extProb {X : Finset H} {p : ↥X → ℝ} (γ : AddChar H ℂ) :
    spectrumCoeff (extProb p) γ =
      ∑ x : ↥X, ((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1) := by
  calc spectrumCoeff (extProb p) γ
      = ∑ x : H, ((extProb p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x) :=
        fourierCoeff_measureDensity_apply_general _ _
    _ = ∑ x : ↥X, ((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1) :=
        sum_extProb_mul_complex

/-- The conjugate spectrum coefficient, as a subtype sum. -/
theorem conj_spectrumCoeff_extProb {X : Finset H} {p : ↥X → ℝ}
    (γ : AddChar H ℂ) :
    (starRingEnd ℂ) (spectrumCoeff (extProb p) γ) =
      ∑ x : ↥X, ((p x : ℝ) : ℂ) * (γ x.1) := by
  rw [spectrumCoeff_extProb, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp

/-- **Convolution-Fourier for `tripleAt`** (in the subtype convention):
summing `tripleAt p ·` against `conj (γ ·)` over the whole group
factors as `a_γ · a_γ · conj(a_γ)`.  Finite-sum rearrangement only:
swap the four sums, collapse the `t`-sum to the single solution
`t = x + y - z`, and use `conj (γ (x + y - z)) =
conj (γ x)·conj (γ y)·γ z`. -/
theorem sum_tripleAt_mul_conj {X : Finset H} {p : ↥X → ℝ} (γ : AddChar H ℂ) :
    (∑ t : H, ((tripleAt p t : ℝ) : ℂ) * (starRingEnd ℂ) (γ t)) =
      (∑ x : ↥X, ((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1)) *
        (∑ x : ↥X, ((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1)) *
        (∑ x : ↥X, ((p x : ℝ) : ℂ) * (γ x.1)) := by
  classical
  have hinner : ∀ x y z : ↥X,
      (∑ t : H, (if (x : H) + (y : H) = (z : H) + t
            then ((p x * p y * p z : ℝ) : ℂ) else 0) *
          (starRingEnd ℂ) (γ t)) =
        ((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1) *
          (((p y : ℝ) : ℂ) * (starRingEnd ℂ) (γ y.1)) *
          (((p z : ℝ) : ℂ) * (γ z.1)) := by
    intro x y z
    set t0 : H := (x : H) + (y : H) - (z : H) with ht0
    have hcond : (x : H) + (y : H) = (z : H) + t0 := by
      show (x : H) + (y : H) = (z : H) + ((x : H) + (y : H) - (z : H))
      abel
    have hconjγ : (starRingEnd ℂ) (γ t0) =
        (starRingEnd ℂ) (γ x.1) * (starRingEnd ℂ) (γ y.1) * (γ z.1) := by
      have hγ : γ t0 = γ x.1 * γ y.1 / γ z.1 := by
        show γ ((x : H) + (y : H) - (z : H)) = γ x.1 * γ y.1 / γ z.1
        rw [AddChar.map_sub_eq_div, AddChar.map_add_eq_mul]
      have hγz : (starRingEnd ℂ) (γ z.1) = (γ z.1)⁻¹ :=
        (AddChar.inv_apply_eq_conj γ z.1).symm
      rw [hγ]
      simp [map_div₀, map_mul, hγz]
    calc (∑ t : H, (if (x : H) + (y : H) = (z : H) + t
            then ((p x * p y * p z : ℝ) : ℂ) else 0) *
          (starRingEnd ℂ) (γ t))
        = (if (x : H) + (y : H) = (z : H) + t0
            then ((p x * p y * p z : ℝ) : ℂ) else 0) *
          (starRingEnd ℂ) (γ t0) := by
          apply Finset.sum_eq_single t0
          · intro t _ htne
            rw [ite_eq_right (fun h => htne (by
              show t = (x : H) + (y : H) - (z : H)
              rw [h]; abel))]
            simp
          · intro hnot
            exact absurd (Finset.mem_univ t0) hnot
      _ = ((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1) *
            (((p y : ℝ) : ℂ) * (starRingEnd ℂ) (γ y.1)) *
            (((p z : ℝ) : ℂ) * (γ z.1)) := by
          rw [ite_eq_left hcond, hconjγ]
          push_cast
          ring
  have htermreal : ∀ (x y z : ↥X) (t : H),
      (((if (x : H) + (y : H) = (z : H) + t
          then p x * p y * p z else 0 : ℝ)) : ℂ) *
        (starRingEnd ℂ) (γ t) =
      (if (x : H) + (y : H) = (z : H) + t
        then ((p x * p y * p z : ℝ) : ℂ) else 0) *
        (starRingEnd ℂ) (γ t) := by
    intro x y z t
    by_cases h : (x : H) + (y : H) = (z : H) + t <;> simp [h]
  calc (∑ t : H, ((tripleAt p t : ℝ) : ℂ) * (starRingEnd ℂ) (γ t))
      = ∑ t : H, ∑ x : ↥X, ∑ y : ↥X, ∑ z : ↥X,
          (if (x : H) + (y : H) = (z : H) + t
            then ((p x * p y * p z : ℝ) : ℂ) else 0) *
            (starRingEnd ℂ) (γ t) := by
        apply Finset.sum_congr rfl
        intro t _
        unfold tripleAt
        simp only [Complex.ofReal_sum]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => htermreal x y z t
    _ = ∑ x : ↥X, ∑ t : H, ∑ y : ↥X, ∑ z : ↥X,
          (if (x : H) + (y : H) = (z : H) + t
            then ((p x * p y * p z : ℝ) : ℂ) else 0) *
            (starRingEnd ℂ) (γ t) := Finset.sum_comm
    _ = ∑ x : ↥X, ∑ y : ↥X, ∑ t : H, ∑ z : ↥X,
          (if (x : H) + (y : H) = (z : H) + t
            then ((p x * p y * p z : ℝ) : ℂ) else 0) *
            (starRingEnd ℂ) (γ t) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : ↥X, ∑ y : ↥X, ∑ z : ↥X, ∑ t : H,
          (if (x : H) + (y : H) = (z : H) + t
            then ((p x * p y * p z : ℝ) : ℂ) else 0) *
            (starRingEnd ℂ) (γ t) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_comm
    _ = ∑ x : ↥X, ∑ y : ↥X, ∑ z : ↥X,
          ((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1) *
            (((p y : ℝ) : ℂ) * (starRingEnd ℂ) (γ y.1)) *
            (((p z : ℝ) : ℂ) * (γ z.1)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => hinner x y z
    _ = (∑ x : ↥X, ((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1)) *
          (∑ x : ↥X, ((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1)) *
          (∑ x : ↥X, ((p x : ℝ) : ℂ) * (γ x.1)) := by
        calc (∑ x : ↥X, ∑ y : ↥X, ∑ z : ↥X,
              ((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1) *
                (((p y : ℝ) : ℂ) * (starRingEnd ℂ) (γ y.1)) *
                (((p z : ℝ) : ℂ) * (γ z.1)))
            = ∑ x : ↥X, ∑ y : ↥X,
                (((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1) *
                  (((p y : ℝ) : ℂ) * (starRingEnd ℂ) (γ y.1))) *
                  (∑ z : ↥X, ((p z : ℝ) : ℂ) * (γ z.1)) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
                (Finset.mul_sum Finset.univ _ _).symm
          _ = ∑ x : ↥X,
                (((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1) *
                  (∑ y : ↥X, ((p y : ℝ) : ℂ) * (starRingEnd ℂ) (γ y.1))) *
                  (∑ z : ↥X, ((p z : ℝ) : ℂ) * (γ z.1)) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = (∑ x : ↥X, ((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1)) *
                (∑ x : ↥X, ((p x : ℝ) : ℂ) * (starRingEnd ℂ) (γ x.1)) *
                (∑ x : ↥X, ((p x : ℝ) : ℂ) * (γ x.1)) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- **G1a identification**: `fourierCoeff (psiAt p ·) γ =
psiCoeff (extProb p) (energy X p) γ`, exactly, for `0 < energy X p`.
The normalizations align: Sub572's `/E` and FiniteFourier's `1/M`
together give Sub574's `/(M·E)`, and `‖a‖²·a = a·a·conj a`. -/
theorem fourierCoeff_psiAt_eq_psiCoeff {X : Finset H} {p : ↥X → ℝ}
    (hE : 0 < energy X p) (γ : AddChar H ℂ) :
    fourierCoeff (fun t : H => ((psiAt p t : ℝ) : ℂ)) γ =
      psiCoeff (extProb p) (energy X p) γ := by
  have hMne : ((Fintype.card H : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hEne : ((energy X p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have hsum : (∑ t : H, ((psiAt p t : ℝ) : ℂ) * (starRingEnd ℂ) (γ t)) =
      (∑ t : H, ((tripleAt p t : ℝ) : ℂ) * (starRingEnd ℂ) (γ t)) /
        ((energy X p : ℝ) : ℂ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    unfold psiAt
    push_cast
    rw [div_mul_eq_mul_div]
  unfold fourierCoeff
  rw [hsum, sum_tripleAt_mul_conj, ← spectrumCoeff_extProb,
    ← conj_spectrumCoeff_extProb]
  have hnormsq : ((‖spectrumCoeff (extProb p) γ‖ ^ 2 : ℝ) : ℂ) =
      spectrumCoeff (extProb p) γ *
        (starRingEnd ℂ) (spectrumCoeff (extProb p) γ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold psiCoeff
  rw [hnormsq]
  push_cast
  field_simp

/-- **Sub574 `hrep`, discharged**: the Sub572 certificate `psiAt p`
has the Fourier expansion with coefficients `psiCoeff (extProb p)
(energy X p)`, by `fourier_inversion` and
`fourierCoeff_psiAt_eq_psiCoeff`. -/
theorem psiAt_eq_sum_psiCoeff {X : Finset H} {p : ↥X → ℝ}
    (hE : 0 < energy X p) :
    ∀ x : H, ((psiAt p x : ℝ) : ℂ) =
      ∑ γ, psiCoeff (extProb p) (energy X p) γ * γ x := by
  intro x
  calc ((psiAt p x : ℝ) : ℂ)
      = ∑ γ, fourierCoeff (fun t : H => ((psiAt p t : ℝ) : ℂ)) γ * γ x :=
        fourier_inversion (fun t : H => ((psiAt p t : ℝ) : ℂ)) x
    _ = ∑ γ, psiCoeff (extProb p) (energy X p) γ * γ x :=
        Finset.sum_congr rfl fun γ _ => by
          rw [fourierCoeff_psiAt_eq_psiCoeff hE]

end G1aIdentification

/-! ## G1b — arc boxes over `Λ₀`, base phase `δ₀ = 2π/L`, and the `3/8` assembly

Sub574 reduced the main-term oscillation to the base phase hypothesis
`hbase : ∀ γ ∈ Λ₀, ‖γ x − γ y‖ ≤ δ₀` together with
`hsmall : (|Λ₀|·δ₀)·D ≤ 1/8`, but stated `hbase` for **all** pairs
`x, y : H` (its `abs_sub_le_three_eighths_of_Lambda0_phase` feeds a
global `hmain`).  For boxes one only has the phase bound for pairs in a
common box, so §G1b proves a **pairwise** assembly
(`abs_sub_le_three_eighths_of_pair`, main term at the single pair) and
then derives Sub574's phase bound from concrete arc boxes:

* `inArcC a ℓ z`: `z = e^{2πir}` for some `r ∈ [a, a+ℓ)` (lift arc on
  the complex unit circle; the `AddCircle 1` arcs of Sub574 transport
  along `θ ↦ e^{2πiθ}`);
* chord bound `‖u − v‖ ≤ 2πℓ` inside one arc
  (`norm_exp_sub_one_le`: `‖e^{iθ} − 1‖² = 4sin²(θ/2) ≤ θ²`);
* boxes `arcBox Λ₀ L q x` indexed by `q : ↥Λ₀ → Fin L`, the `j`-th
  coordinate arc `[q_j/L, (q_j+1)/L)` for the character `γ_j`;
  points in one box satisfy `‖γ x − γ y‖ ≤ 2π/L =: δ₀` for every
  `γ ∈ Λ₀` (`norm_sub_le_of_arcBox`);
* arithmetic: `16π·D·|Λ₀| ≤ L` implies `(|Λ₀|·δ₀)·D ≤ 1/8`
  (LOWD-CLOSE §5.2's `L ≥ 16π·D₀·d`, with `F-b`'s `2π` chord factor).

The remaining explicit hypotheses of the capstone are exactly the
Stage-1 interfaces that were already explicit there: the box cover
`hcover` (every `F₀`-point lies in some arc box — existence of the
index `q` from a real lift of each unit value `γ x`; not formalized
here, see `FORMALIZE-STAGE3.md`), the recurrence `hrec` (discharged in
Sub574 from odd `M` + `hQ` + `alphaMid ≤ A`), and the loss bound
`hloss` (the numeric `(★)`, supplied eventually by §G5). -/

section G1bArcBoxes

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- Chord bound on the unit circle: `‖e^{iθ} − 1‖ ≤ |θ|`, via
`‖e^{iθ} − 1‖² = 4·sin²(θ/2) ≤ θ²`. -/
theorem norm_exp_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ θ ^ 2 := by
    have heq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 =
        4 * (Real.sin (θ / 2)) ^ 2 := by
      have h1 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 =
          (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.exp_ofReal_mul_I, Complex.sub_re, Complex.add_re,
          Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
          Complex.mul_I_im, Complex.add_im, Complex.sub_im, Complex.one_im]
        ring
      have h2 : (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 =
          2 - 2 * Real.cos θ := by
        have h := Real.sin_sq_add_cos_sq θ
        linarith only [h]
      have h3 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
        have h := Real.cos_two_mul_eq_one_sub (θ / 2)
        rwa [show 2 * (θ / 2) = θ by ring] at h
      rw [h1, h2, h3]
      ring
    rw [heq]
    have hsin : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
      have h : |Real.sin (θ / 2)| ≤ |(θ / 2 : ℝ)| := Real.abs_sin_le_abs
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using h2
    linarith only [hsin]
  have h3 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    simpa [sq_abs] using hsq
  have h4 := sq_le_sq.mp h3
  simpa [abs_of_nonneg (norm_nonneg _)] using h4

/-- Chord bound for two points of one lifted arc:
`‖e^{2πir} − e^{2πis}‖ ≤ 2π·|r − s|`. -/
theorem norm_exp_sub_exp_le (r s : ℝ) :
    ‖Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * Real.pi * |r - s| := by
  have hfactor : Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((2 * Real.pi * (r - s) : ℝ) : ℂ) * Complex.I) - 1) := by
    have harg : ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I +
          ((2 * Real.pi * (r - s) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [mul_sub, mul_one, ← Complex.exp_add, harg]
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖Complex.exp (((2 * Real.pi * (r - s) : ℝ) : ℂ) * Complex.I) - 1‖
      ≤ |(2 * Real.pi * (r - s) : ℝ)| := norm_exp_sub_one_le _
    _ = 2 * Real.pi * |r - s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
          abs_of_nonneg Real.pi_pos.le]

/-- Lifted arc on the complex unit circle: `z = e^{2πir}` for some
`r ∈ [a, a + ℓ)`. -/
def inArcC (a ℓ : ℝ) (z : ℂ) : Prop :=
  ∃ r ∈ Set.Ico a (a + ℓ), Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) = z

/-- Two points of one lifted arc differ by at most `2πℓ` in norm. -/
theorem norm_sub_le_of_inArcC {a ℓ : ℝ} {u v : ℂ}
    (hu : inArcC a ℓ u) (hv : inArcC a ℓ v) :
    ‖u - v‖ ≤ 2 * Real.pi * ℓ := by
  obtain ⟨r, hr, hru⟩ := hu
  obtain ⟨s, hs, hsv⟩ := hv
  rw [← hru, ← hsv]
  have habs : |r - s| ≤ ℓ := by
    rw [Set.mem_Ico] at hr hs
    rw [abs_le]
    constructor <;> linarith
  calc ‖Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)‖
      ≤ 2 * Real.pi * |r - s| := norm_exp_sub_exp_le r s
    _ ≤ 2 * Real.pi * ℓ :=
        mul_le_mul_of_nonneg_left habs
          (mul_nonneg (by norm_num) Real.pi_pos.le)

/-- The `Λ₀`-arc box indexed by `q : ↥Λ₀ → Fin L`: `x` lies in the box
iff every `γ ∈ Λ₀` has `γ x` in the `q`-th arc of length `1/L`. -/
def arcBox (Λ0 : Finset (AddChar H ℂ)) (L : ℕ) (q : ↥Λ0 → Fin L) (x : H) :
    Prop :=
  ∀ γ : ↥Λ0, inArcC (((q γ : ℕ) : ℝ) / (L : ℝ)) (1 / (L : ℝ)) (γ.1 x)

open Classical in
/-- Boolean form of `arcBox`, for Sub573's `Q : ι → H → Bool` interface. -/
noncomputable def arcBoxQ (Λ0 : Finset (AddChar H ℂ)) (L : ℕ)
    (q : ↥Λ0 → Fin L) (x : H) : Bool :=
  decide (arcBox Λ0 L q x)

omit [Fintype H] [DecidableEq H] in
theorem arcBoxQ_eq_true_iff {Λ0 : Finset (AddChar H ℂ)} {L : ℕ}
    {q : ↥Λ0 → Fin L} {x : H} :
    arcBoxQ Λ0 L q x = true ↔ arcBox Λ0 L q x := by
  simp [arcBoxQ]

omit [Fintype H] [DecidableEq H] in
/-- **Base phase bound for one arc box**: points in a common `L`-arc box
satisfy `‖γ x − γ y‖ ≤ 2π/L` for every `γ ∈ Λ₀` (so `δ₀ := 2π/L` in
Sub574's `hbase`, now box-local). -/
theorem norm_sub_le_of_arcBox {Λ0 : Finset (AddChar H ℂ)} {L : ℕ}
    (_hL : 0 < L) {q : ↥Λ0 → Fin L} {x y : H}
    (hx : arcBox Λ0 L q x) (hy : arcBox Λ0 L q y) {γ : AddChar H ℂ}
    (hγ : γ ∈ Λ0) :
    ‖γ x - γ y‖ ≤ 2 * Real.pi / (L : ℝ) := by
  have h := norm_sub_le_of_inArcC (hx ⟨γ, hγ⟩) (hy ⟨γ, hγ⟩)
  calc ‖γ x - γ y‖ ≤ 2 * Real.pi * (1 / (L : ℝ)) := h
    _ = 2 * Real.pi / (L : ℝ) := by rw [mul_one_div]

/-- **Pairwise `3/8` assembly** (box-local form of Sub574's
`abs_sub_le_three_eighths_of_fourier_split`): tail `≤ 1/8` at each point
plus main oscillation `≤ 1/8` **at the single pair** `(x, y)` give
`|ψ x − ψ y| ≤ 3/8`. -/
theorem abs_sub_le_three_eighths_of_pair {p : H → ℝ} {E τ : ℝ} {ψ : H → ℝ}
    (hE : 0 < E) (hτ : 0 ≤ τ)
    (hτD : τ * ((∑ x, p x ^ 2) / E) = 1 / 8)
    (hrep : ∀ x, ((ψ x : ℝ) : ℂ) = ∑ γ, psiCoeff p E γ * γ x)
    {x y : H} (hmain : ‖mainFun p E τ x - mainFun p E τ y‖ ≤ 1 / 8) :
    |ψ x - ψ y| ≤ 3 / 8 ∧ ψ y - 3 / 8 ≤ ψ x := by
  have hsplit : ∀ z : H, ((ψ z : ℝ) : ℂ) = mainFun p E τ z + tailFun p E τ z := by
    intro z
    rw [hrep z]
    unfold mainFun tailFun
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun γ => τ ≤ ‖spectrumCoeff p γ‖)
      (fun γ => psiCoeff p E γ * γ z)
    have hfil : Finset.univ.filter (fun γ => ‖spectrumCoeff p γ‖ < τ)
        = Finset.univ.filter (fun γ => ¬ τ ≤ ‖spectrumCoeff p γ‖) := by
      apply Finset.filter_congr
      intro γ _
      simp [not_le]
    rw [hfil]
    exact hpart.symm
  have hdiffC : (((ψ x - ψ y : ℝ)) : ℂ)
      = (mainFun p E τ x - mainFun p E τ y)
        + (tailFun p E τ x - tailFun p E τ y) := by
    push_cast
    rw [hsplit x, hsplit y]
    abel
  have htaill : ‖tailFun p E τ x - tailFun p E τ y‖ ≤ 1 / 4 := by
    calc ‖tailFun p E τ x - tailFun p E τ y‖
        ≤ ‖tailFun p E τ x‖ + ‖tailFun p E τ y‖ := norm_sub_le _ _
      _ ≤ τ * ((∑ x, p x ^ 2) / E) + τ * ((∑ x, p x ^ 2) / E) :=
          add_le_add (norm_tailFun_le hE hτ x) (norm_tailFun_le hE hτ y)
      _ = 1 / 4 := by rw [hτD]; norm_num
  have hnormdiff : ‖(((ψ x - ψ y : ℝ)) : ℂ)‖ ≤ 3 / 8 := by
    rw [hdiffC]
    calc ‖(mainFun p E τ x - mainFun p E τ y)
          + (tailFun p E τ x - tailFun p E τ y)‖
        ≤ ‖mainFun p E τ x - mainFun p E τ y‖
          + ‖tailFun p E τ x - tailFun p E τ y‖ := norm_add_le _ _
      _ ≤ 1 / 8 + 1 / 4 := add_le_add hmain htaill
      _ = 3 / 8 := by norm_num
  have habs : |ψ x - ψ y| ≤ 3 / 8 := by
    have hnormeq : ‖(((ψ x - ψ y : ℝ)) : ℂ)‖ = |ψ x - ψ y| := by
      simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [hnormeq] at hnormdiff
    exact hnormdiff
  refine ⟨habs, ?_⟩
  have h2 := (abs_le.mp habs).1
  linarith only [h2]

/-- **Core G1b assembly (given `Λ₀`).**  With `τ = 1/(8D)`,
`D = (∑ (extProb p)²)/(energy X p)`, the dissociated representation
`hrepΛ` of `S_τ`, and `16π·D·|Λ₀| ≤ L`, any two points of one
`L`-arc box satisfy `|psiAt p x − psiAt p y| ≤ 3/8` (Sub573's
`hoscerr` with `err = 3/8`).  `hrep` is discharged by §G1a; the tail
(`τ·D = 1/8`) and main (`≤ 1/8` from `δ₀ = 2π/L`) bounds are Sub574's. -/
theorem psiAt_sub_le_three_eighths_of_arcBox {X : Finset H} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hE : 0 < energy X p)
    {Dd : ℝ} (hDd : Dd = (∑ x : H, (extProb p x) ^ 2) / energy X p)
    {Λ0 : Finset (AddChar H ℂ)}
    (hrepΛ : ∀ χ ∈ Finset.univ.filter
        (fun γ => (1 / (8 * Dd)) ≤ ‖spectrumCoeff (extProb p) γ‖),
      ∃ ε : AddChar H ℂ → ℤ, (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
        χ = ∑ γ ∈ Λ0, ε γ • γ)
    {L : ℕ} (hLpos : 0 < L)
    (hLge : 16 * Real.pi * Dd * (Λ0.card : ℝ) ≤ (L : ℝ))
    {q : ↥Λ0 → Fin L} {x y : H}
    (hx : arcBox Λ0 L q x) (hy : arcBox Λ0 L q y) :
    |psiAt p x - psiAt p y| ≤ 3 / 8 ∧ psiAt p y - 3 / 8 ≤ psiAt p x := by
  have hp0H : ∀ z, 0 ≤ extProb p z := extProb_nonneg hp0
  have hp1H : (∑ z : H, extProb p z) = 1 := by
    rw [sum_extProb_eq]; exact hp1
  have hDdpos : 0 < Dd := by
    rw [hDd]
    exact div_pos (sum_sq_extProb_pos hp0 hp1) hE
  have hτ : (0 : ℝ) ≤ 1 / (8 * Dd) := by positivity
  have hτD : (1 / (8 * Dd)) * ((∑ z : H, (extProb p z) ^ 2) / energy X p) = 1 / 8 := by
    have hDdne : Dd ≠ 0 := ne_of_gt hDdpos
    rw [← hDd, one_div, mul_inv_rev, mul_comm (Dd⁻¹ * (8 : ℝ)⁻¹) Dd, ← mul_assoc,
      mul_inv_cancel₀ hDdne, one_mul, one_div]
  have hδ0 : (0 : ℝ) ≤ 2 * Real.pi / (L : ℝ) := by positivity
  have hbasepair : ∀ γ ∈ Λ0, ‖γ x - γ y‖ ≤ 2 * Real.pi / (L : ℝ) :=
    fun γ hγ => norm_sub_le_of_arcBox hLpos hx hy hγ
  have hsmall : ((Λ0.card : ℝ) * (2 * Real.pi / (L : ℝ))) *
      ((∑ z : H, (extProb p z) ^ 2) / energy X p) ≤ 1 / 8 := by
    rw [← hDd]
    by_cases hcard : Λ0.card = 0
    · simp [hcard]
    · have hcardpos : (0 : ℝ) < (Λ0.card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hcard
      have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
      have heq : ((Λ0.card : ℝ) * (2 * Real.pi / (L : ℝ))) * Dd =
          (2 * Real.pi * (Λ0.card : ℝ) * Dd) / (L : ℝ) := by ring
      rw [heq, div_le_iff₀ hLposR]
      linarith only [hLge]
  have hmainpair : ‖mainFun (extProb p) (energy X p) (1 / (8 * Dd)) x -
      mainFun (extProb p) (energy X p) (1 / (8 * Dd)) y‖ ≤ 1 / 8 :=
    norm_mainFun_sub_le_one_eighth_of_rep hp0H hp1H hE hδ0 hrepΛ hsmall hbasepair
  have hpair := abs_sub_le_three_eighths_of_pair (p := extProb p)
    (E := energy X p) (τ := 1 / (8 * Dd)) (ψ := fun t => psiAt p t)
    hE hτ hτD (psiAt_eq_sum_psiCoeff hE) hmainpair
  exact hpair

/-- **Existential G1b discharge**: `Λ₀` from Sub573/Sub574
(`exists_Lambda0_rep_of_spectrum` at `τ = 1/(8D)`) and `L` chosen by
the Archimedean property with `L ≥ 16π·D·|Λ₀|`; on every arc box the
`3/8` oscillation bound holds for `psiAt p`. -/
theorem exists_Lambda0_arcBox_hoscerr {X : Finset H} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hE : 0 < energy X p) :
    ∃ (Λ0 : Finset (AddChar H ℂ)) (L : ℕ),
      16 * Real.pi *
          ((∑ x : H, (extProb p x) ^ 2) / energy X p) * (Λ0.card : ℝ) ≤
        (L : ℝ) ∧
      0 < L ∧
      ∀ q : ↥Λ0 → Fin L, ∀ x y : H,
        arcBox Λ0 L q x → arcBox Λ0 L q y →
          |psiAt p x - psiAt p y| ≤ 3 / 8 ∧
            psiAt p y - 3 / 8 ≤ psiAt p x := by
  have hp0H : ∀ z, 0 ≤ extProb p z := extProb_nonneg hp0
  have hp1H : (∑ z : H, extProb p z) = 1 := by
    rw [sum_extProb_eq]; exact hp1
  set Dd : ℝ := (∑ x : H, (extProb p x) ^ 2) / energy X p with hDddef
  have hDdpos : 0 < Dd :=
    div_pos (sum_sq_extProb_pos hp0 hp1) hE
  have hτ : (0 : ℝ) ≤ 1 / (8 * Dd) := by positivity
  obtain ⟨Λ0, _hdis, hrepΛ, _hchang⟩ :=
    exists_Lambda0_rep_of_spectrum hp0H hp1H hτ
  obtain ⟨L0, hL0⟩ := exists_nat_ge (16 * Real.pi * Dd * (Λ0.card : ℝ))
  refine ⟨Λ0, L0 + 1, ?_, by omega, ?_⟩
  · have hcast : ((L0 + 1 : ℕ) : ℝ) = (L0 : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hnn : (0 : ℝ) ≤ (1 : ℝ) := by norm_num
    linarith only [hL0, hnn]
  · intro q x y hx hy
    have hLge : 16 * Real.pi * Dd * (Λ0.card : ℝ) ≤ ((L0 + 1 : ℕ) : ℝ) := by
      have hcast : ((L0 + 1 : ℕ) : ℝ) = (L0 : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith only [hL0]
    exact psiAt_sub_le_three_eighths_of_arcBox hp0 hp1 hE hDddef hrepΛ
      (by omega) hLge hx hy

omit [Fintype H] [DecidableEq H] in
theorem arcBox_card_univ {Λ0 : Finset (AddChar H ℂ)} {L : ℕ} :
    (Finset.univ : Finset (↥Λ0 → Fin L)).card = L ^ Λ0.card := by
  simp

/-- **Capstone: Stage-1 retention `5N/16` with `hoscerr` discharged.**
Given the Stage-1 interfaces `hcover` (arc-box cover of `F₀`), `hrec`
(Sub574 recurrence at `d = |Λ₀|`), and the numeric loss `hloss`
(`(★)`, supplied eventually by §G5), the oscillation hypothesis of
Sub573 `five_mul_card_div_sixteen_le_capacityW_of_osc` now follows
from §G1a+G1b, giving `5·|F₀|/16 ≤ capacityW (F_t)`. -/
theorem five_mul_card_div_sixteen_le_capacityW_of_arcBoxes
    {F : ℕ → Finset H} {t A : ℕ} {p : ↥(F t) → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥(F t) → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy (F t) p ≤ energy (F t) q)
    {Λ0 : Finset (AddChar H ℂ)} {L : ℕ}
    {Dd : ℝ} (hDd : Dd = (∑ x : H, (extProb p x) ^ 2) / energy (F t) p)
    (hrepΛ : ∀ χ ∈ Finset.univ.filter
        (fun γ => (1 / (8 * Dd)) ≤ ‖spectrumCoeff (extProb p) γ‖),
      ∃ ε : AddChar H ℂ → ℤ, (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
        χ = ∑ γ ∈ Λ0, ε γ • γ)
    (hLpos : 0 < L)
    (hLge : 16 * Real.pi * Dd * (Λ0.card : ℝ) ≤ (L : ℝ))
    (hcover : ∀ x ∈ F 0, ∃ q ∈ (Finset.univ : Finset (↥Λ0 → Fin L)),
      arcBoxQ Λ0 L q x = true)
    (hrec : ∀ i, i < t → ∀ q ∈ (Finset.univ : Finset (↥Λ0 → Fin L)),
      boxCard F (arcBoxQ Λ0 L) i q ≤
        (2 ^ Λ0.card * A) * (1 + boxCard F (arcBoxQ Λ0 L) (i + 1) q))
    (hloss : ((Finset.univ : Finset (↥Λ0 → Fin L)).card : ℝ) *
        (lossSum (2 ^ Λ0.card * A) t : ℝ) ≤ ((F 0).card : ℝ) / 2) :
    5 * ((F 0).card : ℝ) / 16 ≤ capacityW (F t) := by
  have hE : 0 < energy (F t) p := energy_pos_of_minimizer hp0 hp1 hmin
  apply five_mul_card_div_sixteen_le_capacityW_of_osc hp0 hp1 hmin hcover hrec _ hloss
  intro q _ hg x _hxF hxQ
  obtain ⟨y, hyF, hyQ⟩ := hg
  have h1 : (1 : ℝ) ≤ psiAt p y :=
    one_le_psiAt_of_minimizer hp0 hp1 hmin ⟨y, hyF⟩
  have h2 := psiAt_sub_le_three_eighths_of_arcBox hp0 hp1 hE hDd hrepΛ hLpos hLge
    (arcBoxQ_eq_true_iff.mp hxQ) (arcBoxQ_eq_true_iff.mp hyQ)
  linarith only [h1, h2.2]

end G1bArcBoxes

-- Axiom probes (expected: only propext, Classical.choice, Quot.sound).
section AxiomProbes
#print axioms intCast_injOn_Icc
#print axioms intCast_add_eq_add_of_mem_Icc
#print axioms cast_add_eq_two_mul_cast
#print axioms add_eq_two_mul_of_cast_add_eq
#print axioms zmodMid_cast_of_add_eq
#print axioms exists_zmodMid_cast_eq
#print axioms sum_pushProb
#print axioms energy_pushProb_cast
#print axioms tripleAt_pushProb_cast
#print axioms psiAt_pushProb_cast
#print axioms alphaMid_cast_eq
#print axioms deltaA_le_delta_add_log_three
#print axioms log_two_add_le_of_le
#print axioms hull_logLambda_le_half
#print axioms exists_eventually_hstar
#print axioms spectrumCoeff_extProb
#print axioms conj_spectrumCoeff_extProb
#print axioms sum_extProb_sq
#print axioms sum_tripleAt_mul_conj
#print axioms fourierCoeff_psiAt_eq_psiCoeff
#print axioms psiAt_eq_sum_psiCoeff
#print axioms norm_exp_sub_one_le
#print axioms norm_exp_sub_exp_le
#print axioms norm_sub_le_of_inArcC
#print axioms norm_sub_le_of_arcBox
#print axioms abs_sub_le_three_eighths_of_pair
#print axioms psiAt_sub_le_three_eighths_of_arcBox
#print axioms exists_Lambda0_arcBox_hoscerr
#print axioms arcBox_card_univ
#print axioms five_mul_card_div_sixteen_le_capacityW_of_arcBoxes
end AxiomProbes

end Erdos787Analytic.RetentionStage3
